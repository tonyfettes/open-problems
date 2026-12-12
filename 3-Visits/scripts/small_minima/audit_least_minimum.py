#!/usr/bin/env python3
"""Audit check_least_minimum.cpp replay logs, coverage ledgers, and canonical words.

Usage:
  # Audit a full minimum-a run against a committed ledger (and optional word dump):
  python3 3-Visits/scripts/small_minima/audit_least_minimum.py --minimum 9 --ledger 3-Visits/data/least_minimum_nine.csv replay.log [words.txt]

  # Audit a targeted subset of (second, n) pairs (e.g. the 27 open a=14 profiles):
  python3 3-Visits/scripts/small_minima/audit_least_minimum.py --subset --ledger 3-Visits/data/least_minimum_fourteen_27.csv replay.log [words.txt]

  # Build a CSV ledger from a verified replay log (after checking coverage & tree accounting):
  python3 3-Visits/scripts/small_minima/audit_least_minimum.py --minimum 9 --write-ledger 3-Visits/data/least_minimum_nine.csv replay.log [words.txt]
"""
import argparse
import csv
import re
import sys
from pathlib import Path

COLUMNS = [
    "a", "second", "n", "boxes", "words", "splits", "empty", "structural",
    "cache_hits", "cache_probes", "cache_inserts", "cache_dominated",
    "cache_evictions", "cache_peak", "edf", "clock", "dfs", "ms", "status",
]


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def global_max_n(minimum: int) -> int:
    bound = 0
    while (2 * (bound + 1) - 7 * minimum) <= 0 or (
        2 * (bound + 1) - 7 * minimum
    ) ** 2 < 45 * minimum * minimum:
        bound += 1
    return bound


def check_row_invariants(r: dict, expected_a: int | None = None) -> None:
    if expected_a is not None:
        require(int(r["a"]) == expected_a, f"wrong minimum in row: {r}")
    leaves = sum(int(r[k]) for k in ("words", "splits", "empty", "structural"))
    expected_boxes = 2 * leaves - 1 if leaves else 0
    require(int(r["boxes"]) == expected_boxes, f"wrong tree accounting: {r}")
    require(int(r["cache_hits"]) <= int(r["words"]), f"wrong cache count: {r}")


def parse_log(log_path: Path):
    rows = []
    branches = {}
    for line in log_path.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        fields = dict(re.findall(r"(\w+)=(\d+)", line))
        if "boxes" in fields:
            require(line.endswith(" verified"), f"unverified row: {line}")
            fields["status"] = "verified"
            rows.append(fields)
        elif "sizes_verified" in fields:
            p = int(fields["second"])
            kind = line.split()[-1]
            require(kind in ("branch_verified", "range_verified"), f"incomplete branch: {line}")
            branches[(int(fields["a"]), p)] = (int(fields["sizes_verified"]), kind)
    return rows, branches


def audit_words(word_path: Path, rows: list[dict], max_n: int) -> int:
    count = 0
    with word_path.open() as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            parts = list(map(int, line.split()))
            n, word = parts[0], parts[1:]
            require(1 <= n <= max_n and len(word) == 3 * n, f"wrong word length for n={n}")
            visits, last, req = [0] * n, [0] * n, [0] * n
            for day, j in enumerate(word, 1):
                require(0 <= j < n, f"bad label {j} for n={n}")
                visits[j] += 1
                req[j] = max(req[j], day - last[j])
                last[j] = day
            require(visits == [3] * n and req == sorted(req), "bad canonical word")
            count += 1
    expected_inserts = sum(int(r["cache_inserts"]) for r in rows)
    require(
        count == expected_inserts,
        f"wrong word count: got {count}, expected {expected_inserts}",
    )
    return count


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--minimum", type=int, default=None)
    ap.add_argument("--subset", action="store_true")
    ap.add_argument("--ledger", type=Path, default=None)
    ap.add_argument("--write-ledger", type=Path, default=None)
    ap.add_argument("log", type=Path)
    ap.add_argument("words", type=Path, nargs="?", default=None)
    args = ap.parse_args()

    rows, branches = parse_log(args.log)
    require(len(rows) > 0, "no verified rows found")
    a_vals = {int(r["a"]) for r in rows}
    require(len(a_vals) == 1, f"mixed minima in log: {a_vals}")
    a = args.minimum if args.minimum is not None else next(iter(a_vals))
    bound = global_max_n(a)

    for r in rows:
        check_row_invariants(r, a)

    pairs = [(int(r["second"]), int(r["n"])) for r in rows]
    require(len(pairs) == len(set(pairs)), "duplicate (second, n) pair in log")

    if not args.subset:
        require(args.minimum is not None, "--minimum required for full-minimum audit")
        wanted = {(p, n) for p in range(a, 3 * a) for n in range(p + 2, bound + 1)}
        require(set(pairs) == wanted, f"missing or extra pairs: got {len(pairs)}, wanted {len(wanted)}")
        for p in range(a, 3 * a):
            require(
                branches.get((a, p)) == (bound - p - 1, "branch_verified"),
                f"incomplete branch p={p}: {branches.get((a, p))}",
            )

    if args.write_ledger is not None:
        args.write_ledger.parent.mkdir(parents=True, exist_ok=True)
        sorted_rows = sorted(rows, key=lambda r: (int(r["second"]), int(r["n"])))
        with args.write_ledger.open("w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=COLUMNS)
            w.writeheader()
            for r in sorted_rows:
                w.writerow({k: r[k] for k in COLUMNS})

    if args.ledger is not None:
        with args.ledger.open(newline="") as f:
            expected = list(csv.DictReader(f))
        for e in expected:
            require(e["status"] == "verified", f"unverified ledger row: {e}")
            check_row_invariants(e, a)
        exp_pairs = {(int(e["second"]), int(e["n"])): e for e in expected}
        require(len(exp_pairs) == len(expected), "duplicate pair in ledger")
        require(set(pairs) == set(exp_pairs.keys()), "log pairs do not match ledger pairs")
        for r in rows:
            e = exp_pairs[(int(r["second"]), int(r["n"]))]
            lhs = {k: r[k] for k in COLUMNS if k not in ("ms", "status")}
            rhs = {k: e[k] for k in COLUMNS if k not in ("ms", "status")}
            require(lhs == rhs, f"non-time metrics disagree for p={r['second']} n={r['n']}: {lhs} != {rhs}")

    total_boxes = sum(int(r["boxes"]) for r in rows)
    print(f"Verified a={a}: {len(rows)} pairs, {total_boxes} boxes"
          + (" (matched ledger)." if args.ledger else "."))

    if args.words is not None:
        wcnt = audit_words(args.words, rows, bound)
        print(f"Independently replayed {wcnt} canonical words.")


if __name__ == "__main__":
    main()
