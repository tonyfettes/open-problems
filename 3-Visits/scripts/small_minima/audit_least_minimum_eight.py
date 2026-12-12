#!/usr/bin/env python3
"""Audit a complete minimum-eight checker replay against the committed ledger.

Usage: python3 scripts/small_minima/audit_least_minimum_eight.py replay.log [words.txt]
The optional word dump must be produced from an initially empty file with
CHECK_LEAST_DUMP_WORDS set. This audits coverage accounting and physical words,
not the theorem-based pruning or a proof trace for every search box.
"""
import csv
import re
import sys
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    ledger = Path(__file__).resolve().parents[2] / "data" / "least_minimum_eight.csv"
    with ledger.open(newline="") as f:
        expected = list(csv.DictReader(f))
    rows = []
    branches = {}
    for line in Path(sys.argv[1]).read_text().splitlines():
        fields = dict(re.findall(r"(\w+)=(\d+)", line))
        if "boxes" in fields:
            require(line.endswith(" verified"), line)
            rows.append(fields)
        elif "sizes_verified" in fields:
            p = int(fields["second"])
            require(line.endswith(" branch_verified") and fields["a"] == "8"
                    and p not in branches, line)
            branches[p] = int(fields["sizes_verified"])
    wanted = {(p, n) for p in range(8, 24) for n in range(p + 2, 55)}
    for records in (rows, expected):
        require(len(records) == len(wanted) == 600, "wrong row count")
        require({(int(r["second"]), int(r["n"])) for r in records} == wanted,
                "missing or duplicate pair")
        for r in records:
            require(r["a"] == "8", "wrong minimum")
            leaves = sum(int(r[k]) for k in ("words", "splits", "empty", "structural"))
            require(int(r["boxes"]) == (2 * leaves - 1 if leaves else 0),
                    f"wrong tree accounting: {r}")
            require(int(r["cache_hits"]) <= int(r["words"]), "wrong cache count")
    require(branches == {p: 53 - p for p in range(8, 24)}, "incomplete branches")
    by_pair = {(r["second"], r["n"]): r for r in expected}
    for r in rows:
        e = by_pair[r["second"], r["n"]]
        require(e["status"] == "verified", "unverified ledger row")
        require({k: v for k, v in r.items() if k != "ms"} ==
                {k: v for k, v in e.items() if k not in ("ms", "status", "log")},
                f"non-time metrics disagree for p={r['second']} n={r['n']}")
    print(f"Verified {len(rows)} pairs, {sum(int(r['boxes']) for r in rows)} boxes; "
          "all non-time metrics match the ledger.")
    if len(sys.argv) == 3:
        count = 0
        for line in Path(sys.argv[2]).read_text().splitlines():
            n, *word = map(int, line.split())
            require(1 <= n <= 54 and len(word) == 3*n, "wrong word length")
            visits, last, req = [0]*n, [0]*n, [0]*n
            for day, j in enumerate(word, 1):
                require(0 <= j < n, "bad label")
                visits[j] += 1
                req[j] = max(req[j], day - last[j])
                last[j] = day
            require(visits == [3]*n and req == sorted(req), "bad canonical word")
            count += 1
        require(count == sum(int(r["cache_inserts"]) for r in rows), "wrong word count")
        print(f"Independently replayed {count} canonical words.")


if __name__ == "__main__":
    main()
