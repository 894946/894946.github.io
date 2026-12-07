#!/usr/bin/env python3
"""
Muslimoon Global Arena (MGA) — Zero-Cost Firebase Spark ($0) CDN Leaderboard Aggregator.

Architecture (Master Plan Sections 7.1, 7.2, 8, 12.6, 16.1):
  1. Runs on GitHub Actions every 30 minutes (free tier) using Firebase Admin SDK.
  2. Performs incremental delta reads (`where("updatedAt", ">", lastCursor)`) on `arena_profiles`
     to preserve Spark's 50,000 daily read quota.
  3. Runs statistical anti-cheat audit (Shadow-Review exclusion for `trustScore < 50`, bounds checks,
     and strict Google/Huawei verified `photoUrl` allowlisting).
  4. Generates Section 16.1 frozen JSON/GZIP (`.jgz`) snapshots for zero-read CDN serving:
       - global_overall_top1000.jgz
       - country_<ISO>.jgz
       - disc_<KEY>.jgz  (all 7 disciplines: quran, seerah, hadith, fiqh, history, aqeedah, arabic)
       - nations_cup.jgz
       - hall_of_fame.jgz
       - elo_histogram.json  (100 buckets, minElo=400, step=31)
       - crowd_stats.jgz
       - season_<ID>_final_winners.jgz  (SHA-256(uid) -> reward tier, zero raw UIDs)
       - boards_manifest.json  (SHA-256 integrity manifest)

Usage:
  Self-test (zero credentials, stdlib only):
      python tools/arena_leaderboard_aggregator.py --dry-run-self-test

  Live Firebase Admin SDK incremental run:
      python tools/arena_leaderboard_aggregator.py \
          --output-dir github-pages-site/packs/competitions/v1/boards \
          --state-file .arena_aggregator_state.json \
          --season-id S01_2027_Q1
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
import re
import sys
import tempfile
import time
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

SCHEMA_VERSION = 1
DEFAULT_SEASON_ID = "S01_2027_Q1"
MIN_ELO = 400
MAX_ELO = 3500
HISTOGRAM_STEP = 31
HISTOGRAM_BUCKETS = 100
SHADOW_REVIEW_TRUST_THRESHOLD = 50
TOP_GLOBAL_LIMIT = 1000
TOP_COUNTRY_LIMIT = 500
TOP_DISCIPLINE_LIMIT = 500
TOP_HALL_OF_FAME_LIMIT = 200

DISCIPLINE_KEYS: Tuple[str, ...] = (
    "quran",
    "seerah",
    "hadith",
    "fiqh",
    "history",
    "aqeedah",
    "arabic",
)

CONTINENT_CODES = {"ME", "AF", "EU", "AS", "NA", "SA", "OC"}

DIVISION_THRESHOLDS: Tuple[Tuple[int, str], ...] = (
    (400, "DIV_01"),
    (1100, "DIV_02"),
    (1250, "DIV_03"),
    (1400, "DIV_04"),
    (1550, "DIV_05"),
    (1700, "DIV_06"),
    (1850, "DIV_07"),
    (2000, "DIV_08"),
    (2200, "DIV_09"),
    (2400, "DIV_10"),
)

ALLOWED_PHOTO_URL_RE = re.compile(
    r"^https://(lh[0-9]\.googleusercontent\.com|"
    r"([a-z0-9-]+\.)*(huawei\.com|huaweicloud\.com|hicloud\.com|dbankcdn\.com))/"
    r"[^\s]*$",
    re.IGNORECASE,
)

ISO_COUNTRY_RE = re.compile(r"^[A-Z]{2}$")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_str(text: str) -> str:
    return sha256_hex(text.encode("utf-8"))


def sanitize_photo_url(raw: Any) -> Optional[str]:
    if not isinstance(raw, str):
        return None
    trimmed = raw.strip()
    if not trimmed or len(trimmed) > 1024:
        return None
    lower = trimmed.lower()
    if ".." in lower or "\\" in lower or "%2e%2e" in lower or "%5c" in lower:
        return None
    if not ALLOWED_PHOTO_URL_RE.match(trimmed):
        return None
    return trimmed


def resolve_division_code(overall_elo: int, global_rank: Optional[int] = None) -> str:
    if global_rank is not None and 1 <= global_rank <= 100 and overall_elo >= 2000:
        return "DIV_10"
    resolved = "DIV_01"
    for min_elo, code in DIVISION_THRESHOLDS:
        if overall_elo >= min_elo:
            resolved = code
    return resolved


def is_profile_anticheat_eligible(profile: Dict[str, Any]) -> Tuple[bool, Optional[str]]:
    """
    Anti-cheat Shadow-Review filter (Section 8 Layer 6).
    Low-trust accounts (`trustScore < 50`) or impossible stats are silently omitted
    from public CDN leaderboards without tipping off the suspected account.
    """
    uid = str(profile.get("uid", "")).strip()
    if not uid or len(uid) > 128:
        return False, "invalid_uid"

    trust_score = int(profile.get("trustScore", 100))
    if trust_score < SHADOW_REVIEW_TRUST_THRESHOLD:
        return False, "shadow_review_low_trust"

    overall_elo = int(profile.get("overallElo", 1200))
    if not (MIN_ELO <= overall_elo <= MAX_ELO):
        return False, "elo_out_of_bounds"

    matches_played = int(profile.get("matchesPlayed", 0))
    matches_won = int(profile.get("matchesWon", 0))
    grand_clears = int(profile.get("grandStageClears", 0))

    if matches_played < 0 or matches_won < 0 or matches_won > matches_played:
        return False, "inconsistent_match_counts"
    if grand_clears < 0 or grand_clears > matches_played:
        return False, "inconsistent_grand_clears"

    display_name = str(profile.get("displayName", "")).strip()
    if len(display_name) < 2 or len(display_name) > 28:
        return False, "invalid_display_name"

    return True, None


def normalize_profile(raw: Dict[str, Any], default_season_id: str) -> Dict[str, Any]:
    country = str(raw.get("countryCode", "EG")).strip().upper()[:2]
    if not ISO_COUNTRY_RE.match(country):
        country = "EG"
    continent = str(raw.get("continentCode", "AF")).strip().upper()
    if continent not in CONTINENT_CODES:
        continent = "AF"

    overall_elo = max(MIN_ELO, min(MAX_ELO, int(raw.get("overallElo", 1200))))
    season_elo = max(MIN_ELO, min(MAX_ELO, int(raw.get("seasonOverallElo", overall_elo))))

    raw_disc = raw.get("disciplineElos")
    disc_elos: Dict[str, int] = {}
    if isinstance(raw_disc, dict):
        for k in DISCIPLINE_KEYS:
            val = raw_disc.get(k, overall_elo)
            try:
                disc_elos[k] = max(MIN_ELO, min(MAX_ELO, int(val)))
            except (TypeError, ValueError):
                disc_elos[k] = overall_elo
    else:
        for k in DISCIPLINE_KEYS:
            disc_elos[k] = overall_elo

    return {
        "uid": str(raw.get("uid", "")).strip(),
        "displayName": str(raw.get("displayName", "")).strip()[:28],
        "photoUrl": sanitize_photo_url(raw.get("photoUrl")),
        "avatarId": str(raw.get("avatarId", "emblem_andalus_01")).strip() or "emblem_andalus_01",
        "frameId": str(raw.get("frameId", "frame_initiate_bronze")).strip() or "frame_initiate_bronze",
        "countryCode": country,
        "continentCode": continent,
        "seasonId": str(raw.get("seasonId", default_season_id)).strip() or default_season_id,
        "overallElo": overall_elo,
        "seasonOverallElo": season_elo,
        "disciplineElos": disc_elos,
        "matchesPlayed": max(0, int(raw.get("matchesPlayed", 0))),
        "matchesWon": max(0, int(raw.get("matchesWon", 0))),
        "grandStageClears": max(0, int(raw.get("grandStageClears", 0))),
        "dailyStreak": max(0, int(raw.get("dailyStreak", 0))),
        "trustScore": max(0, min(100, int(raw.get("trustScore", 100)))),
    }


def build_leaderboard_entry(
    profile: Dict[str, Any],
    rank: int,
    elo_override: Optional[int] = None,
    global_rank_for_division: Optional[int] = None,
) -> Dict[str, Any]:
    elo_val = profile["overallElo"] if elo_override is None else elo_override
    return {
        "rank": rank,
        "uid": profile["uid"],
        "displayName": profile["displayName"],
        "photoUrl": profile["photoUrl"],
        "avatarId": profile["avatarId"],
        "frameId": profile["frameId"],
        "countryCode": profile["countryCode"],
        "continentCode": profile["continentCode"],
        "overallElo": elo_val,
        "seasonOverallElo": profile["seasonOverallElo"],
        "divisionCode": resolve_division_code(elo_val, global_rank_for_division),
        "grandStageClears": profile["grandStageClears"],
        "dailyStreak": profile["dailyStreak"],
    }


def build_elo_histogram(profiles: List[Dict[str, Any]], season_id: str) -> Dict[str, Any]:
    buckets = [0] * HISTOGRAM_BUCKETS
    for p in profiles:
        elo = p["overallElo"]
        idx = (elo - MIN_ELO) // HISTOGRAM_STEP
        idx = max(0, min(HISTOGRAM_BUCKETS - 1, idx))
        buckets[idx] += 1
    return {
        "seasonId": season_id,
        "totalPlayers": len(profiles),
        "minElo": MIN_ELO,
        "step": HISTOGRAM_STEP,
        "buckets": buckets,
    }


def build_nations_cup_snapshot(
    eligible_profiles: List[Dict[str, Any]],
    season_id: str,
    generated_at_ms: int,
) -> Dict[str, Any]:
    by_country: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
    for p in eligible_profiles:
        by_country[p["countryCode"]].append(p)

    country_scores: List[Tuple[int, int, str, str, int, int]] = []
    for iso, members in by_country.items():
        sorted_members = sorted(members, key=lambda x: (-x["overallElo"], x["uid"]))
        top_slice = sorted_members[:25]
        avg_elo = int(round(sum(m["overallElo"] for m in top_slice) / len(top_slice)))
        total_clears = sum(m["grandStageClears"] for m in members)
        max_streak = max(m["dailyStreak"] for m in members)
        continent = top_slice[0]["continentCode"]
        country_scores.append((avg_elo, len(members), iso, continent, total_clears, max_streak))

    country_scores.sort(key=lambda t: (-t[0], -t[1], t[2]))

    entries: List[Dict[str, Any]] = []
    for idx, (avg_elo, count, iso, continent, total_clears, max_streak) in enumerate(country_scores, start=1):
        entries.append({
            "rank": idx,
            "uid": f"country_{iso}",
            "displayName": iso,
            "photoUrl": None,
            "avatarId": "emblem_sovereign_24" if idx == 1 else "emblem_andalus_01",
            "frameId": "frame_sovereign_gold" if idx <= 3 else "frame_initiate_bronze",
            "countryCode": iso,
            "continentCode": continent,
            "overallElo": avg_elo,
            "seasonOverallElo": avg_elo,
            "divisionCode": resolve_division_code(avg_elo, idx),
            "grandStageClears": total_clears,
            "dailyStreak": max_streak,
        })

    return {
        "schemaVersion": SCHEMA_VERSION,
        "boardKey": "nations_cup",
        "seasonId": season_id,
        "generatedAtMs": generated_at_ms,
        "totalRankedPlayers": len(country_scores),
        "entries": entries,
    }


def build_hall_of_fame_snapshot(
    hall_records: List[Dict[str, Any]],
    eligible_profiles_by_uid: Dict[str, Dict[str, Any]],
    season_id: str,
    generated_at_ms: int,
) -> Dict[str, Any]:
    valid_records: List[Dict[str, Any]] = []
    for rec in hall_records:
        uid = str(rec.get("uid", "")).strip()
        if not uid:
            continue
        prof = eligible_profiles_by_uid.get(uid)
        if prof is not None and prof["trustScore"] < SHADOW_REVIEW_TRUST_THRESHOLD:
            continue
        duration_ms = int(rec.get("totalDurationMs", 0))
        if duration_ms < 18_000:
            continue
        valid_records.append(rec)

    # Sort fastest valid clears first (tie-break: fewer lifelines, then uid)
    valid_records.sort(
        key=lambda r: (
            int(r.get("totalDurationMs", 999_999_999)),
            int(r.get("usedLifelinesCount", 4)),
            str(r.get("uid", "")),
        )
    )

    entries: List[Dict[str, Any]] = []
    for idx, rec in enumerate(valid_records[:TOP_HALL_OF_FAME_LIMIT], start=1):
        uid = str(rec.get("uid", "")).strip()
        prof = eligible_profiles_by_uid.get(uid)
        elo = prof["overallElo"] if prof else 1800
        season_elo = prof["seasonOverallElo"] if prof else elo
        entries.append({
            "rank": idx,
            "uid": uid,
            "displayName": str(rec.get("displayName", prof["displayName"] if prof else "Champion"))[:28],
            "photoUrl": sanitize_photo_url(rec.get("photoUrl")),
            "avatarId": prof["avatarId"] if prof else "emblem_sovereign_24",
            "frameId": prof["frameId"] if prof else "frame_sovereign_gold",
            "countryCode": str(rec.get("countryCode", prof["countryCode"] if prof else "EG")).upper()[:2],
            "continentCode": prof["continentCode"] if prof else "AF",
            "overallElo": elo,
            "seasonOverallElo": season_elo,
            "divisionCode": resolve_division_code(elo, idx),
            "grandStageClears": max(1, prof["grandStageClears"] if prof else 1),
            "dailyStreak": prof["dailyStreak"] if prof else 0,
        })

    return {
        "schemaVersion": SCHEMA_VERSION,
        "boardKey": "hall_of_fame",
        "seasonId": season_id,
        "generatedAtMs": generated_at_ms,
        "totalRankedPlayers": len(valid_records),
        "entries": entries,
    }


def build_final_winners_snapshot(
    global_sorted: List[Dict[str, Any]],
    by_country_sorted: Dict[str, List[Dict[str, Any]]],
    season_id: str,
) -> Dict[str, Any]:
    """
    Privacy-preserving Section 16.1c winners map: `SHA256(uid) -> highest reward tier`.
    Raw Firebase UIDs NEVER appear in this public CDN artifact.
    """
    tiers: Dict[str, str] = {}

    # Priority order: TOP_10 > TOP_100 > TOP_1000 > NATIONAL_TOP_10
    for idx, p in enumerate(global_sorted[:TOP_GLOBAL_LIMIT], start=1):
        uid_hash = sha256_str(p["uid"])
        if idx <= 10:
            tiers[uid_hash] = "TOP_10"
        elif idx <= 100:
            tiers[uid_hash] = "TOP_100"
        else:
            tiers[uid_hash] = "TOP_1000"

    for _, country_list in by_country_sorted.items():
        for p in country_list[:10]:
            uid_hash = sha256_str(p["uid"])
            if uid_hash not in tiers:
                tiers[uid_hash] = "NATIONAL_TOP_10"

    return {
        "seasonId": season_id,
        "tiers": tiers,
    }


def normalize_crowd_stats(raw_crowd_stats: Dict[str, List[int]]) -> Dict[str, Any]:
    normalized: Dict[str, List[int]] = {}
    for q_id, counts in sorted(raw_crowd_stats.items()):
        if not counts or len(counts) < 2:
            continue
        total = sum(max(0, int(c)) for c in counts)
        if total <= 0:
            continue
        pcts = [int(round((max(0, int(c)) * 100.0) / total)) for c in counts]
        diff = 100 - sum(pcts)
        if diff != 0:
            max_idx = max(range(len(pcts)), key=lambda i: pcts[i])
            pcts[max_idx] = max(0, pcts[max_idx] + diff)
        normalized[q_id] = pcts
    return {
        "schemaVersion": SCHEMA_VERSION,
        "stats": normalized,
    }


def write_json_atomic(path: Path, payload: Dict[str, Any], compress_gzip: bool) -> Tuple[int, str]:
    path.parent.mkdir(parents=True, exist_ok=True)
    raw_bytes = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    if compress_gzip:
        out_bytes = gzip.compress(raw_bytes, compresslevel=9, mtime=0)
    else:
        out_bytes = raw_bytes
    tmp_path = path.with_suffix(path.suffix + ".tmp")
    tmp_path.write_bytes(out_bytes)
    os.replace(tmp_path, path)
    return len(out_bytes), sha256_hex(out_bytes)


def generate_all_cdn_boards(
    raw_profiles: Dict[str, Dict[str, Any]],
    hall_of_fame_records: List[Dict[str, Any]],
    raw_crowd_stats: Dict[str, List[int]],
    output_dir: Path,
    season_id: str,
    generated_at_ms: Optional[int] = None,
) -> Dict[str, Any]:
    now_ms = generated_at_ms if generated_at_ms is not None else int(time.time() * 1000)

    eligible: List[Dict[str, Any]] = []
    shadow_excluded_count = 0
    for raw in raw_profiles.values():
        ok, _ = is_profile_anticheat_eligible(raw)
        if not ok:
            shadow_excluded_count += 1
            continue
        eligible.append(normalize_profile(raw, season_id))

    # Deterministic ranking: overallElo DESC, grandStageClears DESC, matchesWon DESC, uid ASC
    global_sorted = sorted(
        eligible,
        key=lambda p: (-p["overallElo"], -p["grandStageClears"], -p["matchesWon"], p["uid"]),
    )
    eligible_by_uid = {p["uid"]: p for p in eligible}
    global_rank_map = {p["uid"]: idx for idx, p in enumerate(global_sorted, start=1)}

    manifest_files: Dict[str, Dict[str, Any]] = {}

    def emit(filename: str, payload: Dict[str, Any], gzipped: bool) -> None:
        size_bytes, digest = write_json_atomic(output_dir / filename, payload, compress_gzip=gzipped)
        manifest_files[filename] = {
            "sizeBytes": size_bytes,
            "sha256": digest,
            "gzipped": gzipped,
        }

    # 1. Global Overall Top 1000 (`global_overall_top1000.jgz`)
    global_entries = [
        build_leaderboard_entry(p, rank=idx, global_rank_for_division=idx)
        for idx, p in enumerate(global_sorted[:TOP_GLOBAL_LIMIT], start=1)
    ]
    emit(
        "global_overall_top1000.jgz",
        {
            "schemaVersion": SCHEMA_VERSION,
            "boardKey": "global_overall_top1000",
            "seasonId": season_id,
            "generatedAtMs": now_ms,
            "totalRankedPlayers": len(global_sorted),
            "entries": global_entries,
        },
        gzipped=True,
    )

    # 2. Country Snapshots (`country_<ISO>.jgz`)
    by_country: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
    for p in global_sorted:
        by_country[p["countryCode"]].append(p)

    for iso, members in sorted(by_country.items()):
        c_entries = [
            build_leaderboard_entry(
                p,
                rank=idx,
                global_rank_for_division=global_rank_map.get(p["uid"]),
            )
            for idx, p in enumerate(members[:TOP_COUNTRY_LIMIT], start=1)
        ]
        emit(
            f"country_{iso}.jgz",
            {
                "schemaVersion": SCHEMA_VERSION,
                "boardKey": f"country_{iso}",
                "seasonId": season_id,
                "generatedAtMs": now_ms,
                "totalRankedPlayers": len(members),
                "entries": c_entries,
            },
            gzipped=True,
        )

    # 3. Seven Discipline Snapshots (`disc_<KEY>.jgz`)
    for disc_key in DISCIPLINE_KEYS:
        disc_sorted = sorted(
            eligible,
            key=lambda p: (-p["disciplineElos"][disc_key], -p["overallElo"], p["uid"]),
        )
        d_entries = [
            build_leaderboard_entry(
                p,
                rank=idx,
                elo_override=p["disciplineElos"][disc_key],
                global_rank_for_division=global_rank_map.get(p["uid"]),
            )
            for idx, p in enumerate(disc_sorted[:TOP_DISCIPLINE_LIMIT], start=1)
        ]
        emit(
            f"disc_{disc_key}.jgz",
            {
                "schemaVersion": SCHEMA_VERSION,
                "boardKey": f"disc_{disc_key}",
                "seasonId": season_id,
                "generatedAtMs": now_ms,
                "totalRankedPlayers": len(disc_sorted),
                "entries": d_entries,
            },
            gzipped=True,
        )

    # 4. Nations Cup (`nations_cup.jgz`)
    emit("nations_cup.jgz", build_nations_cup_snapshot(eligible, season_id, now_ms), gzipped=True)

    # 5. Hall of Fame (`hall_of_fame.jgz`)
    emit(
        "hall_of_fame.jgz",
        build_hall_of_fame_snapshot(hall_of_fame_records, eligible_by_uid, season_id, now_ms),
        gzipped=True,
    )

    # 6. ELO Percentile Histogram (`elo_histogram.json`)
    emit("elo_histogram.json", build_elo_histogram(global_sorted, season_id), gzipped=False)

    # 7. Crowd Consensus Stats (`crowd_stats.jgz`)
    emit("crowd_stats.jgz", normalize_crowd_stats(raw_crowd_stats), gzipped=True)

    # 8. Season Final Winners (`season_<ID>_final_winners.jgz`)
    emit(
        f"season_{season_id}_final_winners.jgz",
        build_final_winners_snapshot(global_sorted, by_country, season_id),
        gzipped=True,
    )

    # 9. Manifest (`boards_manifest.json`)
    manifest = {
        "schemaVersion": SCHEMA_VERSION,
        "seasonId": season_id,
        "generatedAtMs": now_ms,
        "totalRankedPlayers": len(global_sorted),
        "shadowExcludedCount": shadow_excluded_count,
        "files": manifest_files,
    }
    write_json_atomic(output_dir / "boards_manifest.json", manifest, compress_gzip=False)
    return manifest


def load_incremental_state(state_file: Optional[Path]) -> Dict[str, Any]:
    if state_file is None or not state_file.exists():
        return {"lastCursorIso": None, "profiles": {}, "hallOfFame": [], "crowdStats": {}}
    try:
        return json.loads(state_file.read_text(encoding="utf-8"))
    except Exception:
        return {"lastCursorIso": None, "profiles": {}, "hallOfFame": [], "crowdStats": {}}


def save_incremental_state(state_file: Optional[Path], state: Dict[str, Any]) -> None:
    if state_file is None:
        return
    state_file.parent.mkdir(parents=True, exist_ok=True)
    tmp = state_file.with_suffix(state_file.suffix + ".tmp")
    tmp.write_text(json.dumps(state, ensure_ascii=False), encoding="utf-8")
    os.replace(tmp, state_file)


def run_live_firestore_aggregation(
    output_dir: Path,
    state_file: Optional[Path],
    season_id: str,
    credentials_path: Optional[str],
) -> Dict[str, Any]:
    """
    Incremental Firebase Admin SDK delta reader for Spark ($0/month).
    Reads ONLY documents modified after `lastCursorIso`.
    """
    import firebase_admin  # type: ignore
    from firebase_admin import credentials, firestore  # type: ignore

    if not firebase_admin._apps:
        env_json = os.environ.get("FIREBASE_SERVICE_ACCOUNT_JSON", "").strip()
        if env_json:
            cred = credentials.Certificate(json.loads(env_json))
        elif credentials_path:
            cred = credentials.Certificate(credentials_path)
        else:
            raise RuntimeError(
                "Missing FIREBASE_SERVICE_ACCOUNT_JSON env var or --credentials path for live aggregation."
            )
        firebase_admin.initialize_app(cred)

    db = firestore.client()
    state = load_incremental_state(state_file)
    profiles: Dict[str, Dict[str, Any]] = state.get("profiles", {})
    hall_records: List[Dict[str, Any]] = state.get("hallOfFame", [])
    crowd_stats: Dict[str, List[int]] = state.get("crowdStats", {})
    last_cursor_iso: Optional[str] = state.get("lastCursorIso")

    query = db.collection("arena_profiles")
    if last_cursor_iso:
        cursor_dt = datetime.fromisoformat(last_cursor_iso)
        query = query.where("updatedAt", ">", cursor_dt)
    query = query.order_by("updatedAt")

    delta_reads = 0
    newest_cursor_dt: Optional[datetime] = (
        datetime.fromisoformat(last_cursor_iso) if last_cursor_iso else None
    )

    for doc in query.stream():
        delta_reads += 1
        data = doc.to_dict() or {}
        data.setdefault("uid", doc.id)
        updated_at = data.get("updatedAt")
        if hasattr(updated_at, "isoformat"):
            if newest_cursor_dt is None or updated_at > newest_cursor_dt:
                newest_cursor_dt = updated_at
        # Strip non-JSON timestamps before caching in local state
        clean_copy = {
            k: (v.isoformat() if hasattr(v, "isoformat") else v)
            for k, v in data.items()
        }
        profiles[doc.id] = clean_copy

    # Refresh recent Hall of Fame clears (small bounded collection)
    hof_query = db.collection("arena_hall_of_fame").order_by("totalDurationMs").limit(TOP_HALL_OF_FAME_LIMIT)
    fresh_hof: List[Dict[str, Any]] = []
    for doc in hof_query.stream():
        data = doc.to_dict() or {}
        fresh_hof.append({
            k: (v.isoformat() if hasattr(v, "isoformat") else v)
            for k, v in data.items()
        })
    if fresh_hof:
        hall_records = fresh_hof

    # Fallback to bundled crowd stats if none present yet
    if not crowd_stats:
        bundled_crowd = Path(__file__).resolve().parent.parent / "app/src/main/assets/data/arena_crowd_stats_v1.jgz"
        if bundled_crowd.exists():
            parsed = json.loads(gzip.decompress(bundled_crowd.read_bytes()).decode("utf-8"))
            if isinstance(parsed.get("stats"), dict):
                crowd_stats = parsed["stats"]

    state["profiles"] = profiles
    state["hallOfFame"] = hall_records
    state["crowdStats"] = crowd_stats
    state["lastCursorIso"] = (
        newest_cursor_dt.isoformat()
        if newest_cursor_dt is not None
        else datetime.now(timezone.utc).isoformat()
    )
    save_incremental_state(state_file, state)

    manifest = generate_all_cdn_boards(
        raw_profiles=profiles,
        hall_of_fame_records=hall_records,
        raw_crowd_stats=crowd_stats,
        output_dir=output_dir,
        season_id=season_id,
    )
    print(
        f"[ArenaAggregator] Live sync OK: delta_reads={delta_reads}, "
        f"ranked={manifest['totalRankedPlayers']}, shadow_excluded={manifest['shadowExcludedCount']}, "
        f"files={len(manifest['files'])}"
    )
    return manifest


def build_synthetic_self_test_dataset(season_id: str) -> Tuple[Dict[str, Dict[str, Any]], List[Dict[str, Any]], Dict[str, List[int]]]:
    countries = [
        ("EG", "AF"),
        ("SA", "ME"),
        ("ID", "AS"),
        ("TR", "EU"),
        ("MY", "AS"),
        ("GB", "EU"),
        ("US", "NA"),
        ("MA", "AF"),
    ]
    profiles: Dict[str, Dict[str, Any]] = {}
    for i in range(1, 33):
        iso, cont = countries[(i - 1) % len(countries)]
        uid = f"uid_competitor_{i:03d}"
        overall = 1050 + (i * 44)  # 1094 .. 2458
        disc_elos = {
            k: max(MIN_ELO, min(MAX_ELO, overall + ((idx - 3) * 18) + (i % 5) * 7))
            for idx, k in enumerate(DISCIPLINE_KEYS)
        }
        photo = (
            f"https://lh3.googleusercontent.com/a/user_{i}"
            if i % 3 != 0
            else "https://evil.example.com/spoof.png"  # Must be sanitized to None!
        )
        profiles[uid] = {
            "uid": uid,
            "displayName": f"Scholar {i:02d}",
            "photoUrl": photo,
            "avatarId": "emblem_andalus_04",
            "frameId": "frame_sovereign_gold" if overall >= 2200 else "frame_initiate_bronze",
            "countryCode": iso,
            "continentCode": cont,
            "seasonId": season_id,
            "overallElo": overall,
            "seasonOverallElo": overall - 15,
            "disciplineElos": disc_elos,
            "matchesPlayed": 20 + i,
            "matchesWon": 12 + (i // 2),
            "grandStageClears": 2 if i >= 28 else 0,
            "dailyStreak": i % 15,
            "trustScore": 96,
        }

    # Add 3 cheater / shadow-review profiles that MUST be excluded from all public snapshots!
    profiles["uid_cheater_low_trust"] = {
        "uid": "uid_cheater_low_trust",
        "displayName": "BotAccount99",
        "photoUrl": None,
        "countryCode": "EG",
        "continentCode": "AF",
        "seasonId": season_id,
        "overallElo": 3450,
        "seasonOverallElo": 3450,
        "disciplineElos": {k: 3450 for k in DISCIPLINE_KEYS},
        "matchesPlayed": 50,
        "matchesWon": 50,
        "grandStageClears": 10,
        "dailyStreak": 30,
        "trustScore": 25,  # < 50 -> Shadow-Review excluded!
    }
    profiles["uid_cheater_impossible_stats"] = {
        "uid": "uid_cheater_impossible_stats",
        "displayName": "FakeWins",
        "photoUrl": None,
        "countryCode": "SA",
        "continentCode": "ME",
        "seasonId": season_id,
        "overallElo": 2900,
        "seasonOverallElo": 2900,
        "disciplineElos": {k: 2900 for k in DISCIPLINE_KEYS},
        "matchesPlayed": 2,
        "matchesWon": 99,  # Impossible!
        "grandStageClears": 0,
        "dailyStreak": 1,
        "trustScore": 100,
    }
    profiles["uid_cheater_elo_overflow"] = {
        "uid": "uid_cheater_elo_overflow",
        "displayName": "EloOverflow",
        "photoUrl": None,
        "countryCode": "ID",
        "continentCode": "AS",
        "seasonId": season_id,
        "overallElo": 9999,  # Out of 400..3500 bounds!
        "seasonOverallElo": 9999,
        "disciplineElos": {k: 1200 for k in DISCIPLINE_KEYS},
        "matchesPlayed": 10,
        "matchesWon": 5,
        "grandStageClears": 0,
        "dailyStreak": 1,
        "trustScore": 100,
    }

    hall_records = [
        {
            "uid": "uid_competitor_032",
            "displayName": "Scholar 32",
            "photoUrl": "https://lh3.googleusercontent.com/a/user_32",
            "countryCode": "MA",
            "seasonId": season_id,
            "totalDurationMs": 142_000,
            "usedLifelinesCount": 1,
        },
        {
            "uid": "uid_competitor_031",
            "displayName": "Scholar 31",
            "photoUrl": None,
            "countryCode": "US",
            "seasonId": season_id,
            "totalDurationMs": 165_000,
            "usedLifelinesCount": 2,
        },
        {
            # Bot-speed Hall of Fame record (< 18s) MUST be rejected!
            "uid": "uid_competitor_030",
            "displayName": "SpeedBot",
            "photoUrl": None,
            "countryCode": "GB",
            "seasonId": season_id,
            "totalDurationMs": 5_000,
            "usedLifelinesCount": 0,
        },
    ]

    crowd_stats = {
        "Q_QUR_0001": [720, 140, 90, 50],
        "Q_SEE_0001": [15, 68, 10, 7],
        "Q_HAD_0001": [10, 12, 70, 8],
    }
    return profiles, hall_records, crowd_stats


def run_dry_run_self_test(season_id: str, output_dir: Optional[Path] = None) -> int:
    """
    Executes an end-to-end self-test verifying every Section 16.1 frozen contract,
    GZIP decompression, SHA-256 manifest, Shadow-Review exclusion, and photoUrl sanitization.
    """
    tmp_ctx = tempfile.TemporaryDirectory(prefix="arena_aggregator_selftest_") if output_dir is None else None
    target_dir = output_dir if output_dir is not None else Path(tmp_ctx.name)  # type: ignore[union-attr]
    try:
        profiles, hall_records, crowd_stats = build_synthetic_self_test_dataset(season_id)
        manifest = generate_all_cdn_boards(
            raw_profiles=profiles,
            hall_of_fame_records=hall_records,
            raw_crowd_stats=crowd_stats,
            output_dir=target_dir,
            season_id=season_id,
            generated_at_ms=1796400000000,
        )

        # Verify manifest & every file SHA-256
        manifest_path = target_dir / "boards_manifest.json"
        assert manifest_path.exists(), "boards_manifest.json missing"
        assert manifest["totalRankedPlayers"] == 32, f"Expected 32 eligible players, got {manifest['totalRankedPlayers']}"
        assert manifest["shadowExcludedCount"] == 3, f"Expected 3 excluded cheaters, got {manifest['shadowExcludedCount']}"

        for fname, meta in manifest["files"].items():
            fpath = target_dir / fname
            assert fpath.exists(), f"Missing artifact: {fname}"
            raw_bytes = fpath.read_bytes()
            assert len(raw_bytes) == meta["sizeBytes"], f"Size mismatch for {fname}"
            assert sha256_hex(raw_bytes) == meta["sha256"], f"SHA-256 mismatch for {fname}"

        # 1. Verify global_overall_top1000.jgz (Section 16.1b)
        global_doc = json.loads(gzip.decompress((target_dir / "global_overall_top1000.jgz").read_bytes()).decode("utf-8"))
        assert global_doc["schemaVersion"] == 1
        assert global_doc["boardKey"] == "global_overall_top1000"
        assert global_doc["seasonId"] == season_id
        assert global_doc["totalRankedPlayers"] == 32
        entries = global_doc["entries"]
        assert len(entries) == 32
        assert entries[0]["rank"] == 1 and entries[0]["uid"] == "uid_competitor_032"
        assert entries[0]["divisionCode"] == "DIV_10"
        # Ensure zero shadow-reviewed cheaters leaked & zero spoof photoUrls survived
        for idx, e in enumerate(entries, start=1):
            assert e["rank"] == idx
            assert not e["uid"].startswith("uid_cheater_"), f"Cheater leaked: {e['uid']}"
            if e["photoUrl"] is not None:
                assert ALLOWED_PHOTO_URL_RE.match(e["photoUrl"]), f"Unsafe photoUrl leaked: {e['photoUrl']}"
            if idx > 1:
                assert entries[idx - 2]["overallElo"] >= e["overallElo"], "Global entries not sorted descending"

        # 2. Verify all country_<ISO>.jgz files
        for iso in ("EG", "SA", "ID", "TR", "MY", "GB", "US", "MA"):
            c_path = target_dir / f"country_{iso}.jgz"
            assert c_path.exists(), f"Missing country snapshot: {c_path.name}"
            c_doc = json.loads(gzip.decompress(c_path.read_bytes()).decode("utf-8"))
            assert c_doc["boardKey"] == f"country_{iso}"
            assert c_doc["totalRankedPlayers"] == 4
            assert all(e["countryCode"] == iso for e in c_doc["entries"])

        # 3. Verify all 7 discipline snapshots (`disc_<KEY>.jgz`)
        for disc_key in DISCIPLINE_KEYS:
            d_path = target_dir / f"disc_{disc_key}.jgz"
            assert d_path.exists(), f"Missing discipline snapshot: {d_path.name}"
            d_doc = json.loads(gzip.decompress(d_path.read_bytes()).decode("utf-8"))
            assert d_doc["boardKey"] == f"disc_{disc_key}"
            assert len(d_doc["entries"]) == 32

        # 4. Verify nations_cup.jgz & hall_of_fame.jgz
        nc_doc = json.loads(gzip.decompress((target_dir / "nations_cup.jgz").read_bytes()).decode("utf-8"))
        assert nc_doc["boardKey"] == "nations_cup" and len(nc_doc["entries"]) == 8

        hof_doc = json.loads(gzip.decompress((target_dir / "hall_of_fame.jgz").read_bytes()).decode("utf-8"))
        assert hof_doc["boardKey"] == "hall_of_fame"
        assert len(hof_doc["entries"]) == 2, "Bot-speed (<18s) Hall of Fame clear must be rejected"
        assert hof_doc["entries"][0]["uid"] == "uid_competitor_032"

        # 5. Verify elo_histogram.json (Section 16.1c)
        hist = json.loads((target_dir / "elo_histogram.json").read_text(encoding="utf-8"))
        assert hist["seasonId"] == season_id
        assert hist["minElo"] == 400 and hist["step"] == 31
        assert len(hist["buckets"]) == 100
        assert sum(hist["buckets"]) == hist["totalPlayers"] == 32

        # 6. Verify crowd_stats.jgz (Section 16.1c)
        crowd_doc = json.loads(gzip.decompress((target_dir / "crowd_stats.jgz").read_bytes()).decode("utf-8"))
        assert crowd_doc["schemaVersion"] == 1
        assert crowd_doc["stats"]["Q_QUR_0001"] == [72, 14, 9, 5]
        for q_id, pcts in crowd_doc["stats"].items():
            assert sum(pcts) == 100, f"Crowd stats for {q_id} do not sum to 100: {pcts}"

        # 7. Verify season_<ID>_final_winners.jgz privacy (SHA-256 only, zero raw UIDs)
        winners_raw = gzip.decompress((target_dir / f"season_{season_id}_final_winners.jgz").read_bytes()).decode("utf-8")
        assert "uid_competitor_" not in winners_raw, "Raw UID leaked into final winners snapshot!"
        winners_doc = json.loads(winners_raw)
        assert winners_doc["seasonId"] == season_id
        top1_hash = sha256_str("uid_competitor_032")
        assert winners_doc["tiers"].get(top1_hash) == "TOP_10"
        assert sha256_str("uid_cheater_low_trust") not in winners_doc["tiers"]

        print(
            f"[SELF-TEST PASS] Generated & verified {len(manifest['files'])} CDN artifacts "
            f"(global_overall_top1000.jgz, 8 country_*.jgz, 7 disc_*.jgz, nations_cup.jgz, "
            f"hall_of_fame.jgz, elo_histogram.json, crowd_stats.jgz, season_{season_id}_final_winners.jgz) "
            f"— 32 ranked, 3 shadow-excluded, 100% Section 16.1 contract compliance."
        )
        return 0
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


def parse_args(argv: Optional[List[str]] = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Muslimoon Global Arena — Zero-Cost Firebase Spark CDN Leaderboard Aggregator"
    )
    parser.add_argument(
        "--dry-run-self-test",
        action="store_true",
        help="Run offline synthetic self-test verifying all Section 16.1 CDN contracts (no credentials needed).",
    )
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=None,
        help="Directory to write generated .jgz/.json boards (default: github-pages-site/packs/competitions/v1/boards).",
    )
    parser.add_argument(
        "--state-file",
        type=Path,
        default=Path(".arena_aggregator_state.json"),
        help="Path to incremental cursor & local profile cache file.",
    )
    parser.add_argument(
        "--season-id",
        type=str,
        default=DEFAULT_SEASON_ID,
        help="Active Arena season ID (default: S01_2027_Q1).",
    )
    parser.add_argument(
        "--credentials",
        type=str,
        default=None,
        help="Optional path to Firebase service account JSON (overrides FIREBASE_SERVICE_ACCOUNT_JSON env var).",
    )
    return parser.parse_args(argv)


def main(argv: Optional[List[str]] = None) -> int:
    args = parse_args(argv)
    if args.dry_run_self_test:
        return run_dry_run_self_test(season_id=args.season_id, output_dir=args.output_dir)

    out_dir = args.output_dir or Path("github-pages-site/packs/competitions/v1/boards")
    run_live_firestore_aggregation(
        output_dir=out_dir,
        state_file=args.state_file,
        season_id=args.season_id,
        credentials_path=args.credentials,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
