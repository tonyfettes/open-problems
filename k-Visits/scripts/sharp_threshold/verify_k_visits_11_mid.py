#!/usr/bin/env python3
"""Replay the bounded and large-minimum nine-period theorems for eleven visits."""
from fractions import Fraction
import gzip
import json
from pathlib import Path
import subprocess
import tempfile

from verify_k_visits_30 import require

HERE = Path(__file__).resolve().parent
DATA = Path(__file__).resolve().parents[2] / "data" / "sharp_threshold"
CAP = Fraction(37, 42)
STEPS64 = (1, 2, 4, 8, 16, 32, 64)
STEPS16 = (1, 2, 4, 8, 16)

# Exceptional nine-period cells (all with p_1 = 11/2 < p_2 and p_9 = 11 = 2*p_1)
# whose pre-fold ten-period predecessors Q_10(v) are verified directly via 10-letter cycles.
EXCEPTIONS_7_83 = (
    (88, 128, 160, 164, 176, 176, 176, 176, 176),
    (88, 128, 160, 166, 176, 176, 176, 176, 176),
    (88, 128, 160, 168, 176, 176, 176, 176, 176),
)

EXCEPTIONS_9_99 = (
    (88, 126, 160, 166, 176, 176, 176, 176, 176),
    (88, 126, 160, 168, 176, 176, 176, 176, 176),
    (88, 128, 160, 162, 176, 176, 176, 176, 176),
    (88, 128, 160, 164, 176, 176, 176, 176, 176),
    (88, 128, 160, 166, 176, 176, 176, 176, 176),
    (88, 128, 160, 168, 176, 176, 176, 176, 176),
    (88, 130, 160, 160, 176, 176, 176, 176, 176),
    (88, 130, 160, 166, 168, 176, 176, 176, 176),
    (88, 132, 160, 160, 172, 176, 176, 176, 176),
    (88, 134, 160, 160, 168, 176, 176, 176, 176),
    (88, 136, 160, 160, 166, 176, 176, 176, 176),
    (88, 136, 160, 160, 168, 176, 176, 176, 176),
    (88, 140, 160, 160, 160, 176, 176, 176, 176),
    (88, 140, 160, 160, 168, 168, 176, 176, 176),
)


def cyclic_gap_rows64(word):
    require(set(word) == set("ABCDEFGHI"), "nine-letter cycle")
    length = len(word)
    for label in "ABCDEFGHI":
        dates = [i for i, char in enumerate(word) if char == label]
        count = len(dates)
        yield [max(((i + h) // count) * length + dates[(i + h) % count] - dates[i]
                   for i in range(count)) for h in STEPS64]


def cyclic_gap_rows10(word):
    require(set(word) == set("ABCDEFGHIJ"), "ten-letter cycle")
    length = len(word)
    rows = []
    for label in "ABCDEFGHIJ":
        dates = [i for i, char in enumerate(word) if char == label]
        count = len(dates)
        rows.append([max(((i + h) // count) * length + dates[(i + h) % count] - dates[i]
                         for i in range(count)) for h in STEPS16])
    return rows


def balanced_gap_rows64(tree):
    if type(tree) is int:
        require(1 <= tree <= 9, "round-robin group size")
        return [[h * tree for h in STEPS64]] * tree
    require(isinstance(tree, list) and len(tree) == 4, "balanced tree node")
    u, v, left, right = tree
    require(type(u) is int and type(v) is int and 0 < u < v, "balanced split rate")
    rows = []
    for count, child in ((u, left), (v - u, right)):
        for row in balanced_gap_rows64(child):
            rows.append([(v * gap + count - 1) // count for gap in row])
    return rows


def record_rows64(record):
    rows = balanced_gap_rows64(json.loads(record)) if record.startswith("[") else list(cyclic_gap_rows64(record))
    require(len(rows) == 9, "one gap row for each folded task")
    return rows


def exact_pairs16(rows, *, min_d, max_d):
    limit = 18 * 16
    pairs = []
    for row in rows:
        b1 = min(limit, 16 * min(max_d, row[0] - 1) + 1) if row[0] > min_d else 0
        b2 = 0
        for h, gap in zip((2, 4, 8, 16), row[1:5]):
            if gap > min_d:
                b2 = max(b2, 16 * min(max_d, gap - 1) // h + 1)
        pairs.append((b2, b1))
    pairs.sort()
    return tuple(pairs)


def bounded_box(rows, *, grid, min_d, max_d, steps_count):
    coords = []
    for row in rows:
        bound = 0
        for h, gap in zip(STEPS64[:steps_count], row[:steps_count]):
            if gap > min_d:
                bound = max(bound, grid * min(max_d, gap - 1) // h + 1)
        coords.append(bound)
    coords.sort()
    return tuple(coords)


def unbounded_box(rows, *, min_d):
    coords = []
    for row in rows:
        bound = (32 * row[5] + 31) // 32
        for h, gap in zip(STEPS64[:5], row[:5]):
            if gap > min_d:
                bound = max(bound, 32 * (gap - 1) // h + 1)
        coords.append(bound)
    coords.sort()
    return tuple(coords)


def rows10_cover(rows, gap_matrix):
    adj = []
    for r in range(10):
        mask = 0
        for j in range(10):
            if all(limit is None or rows[r][k] <= limit for k, limit in enumerate(gap_matrix[j])):
                mask |= 1 << j
        if not mask:
            return False
        adj.append(mask)
    match_to = [-1] * 10
    for r in range(10):
        seen = 0

        def dfs(u):
            nonlocal seen
            for j in range(10):
                if (adj[u] & (1 << j)) and not (seen & (1 << j)):
                    seen |= 1 << j
                    if match_to[j] == -1 or dfs(match_to[j]):
                        match_to[j] = u
                        return True
            return False

        if not dfs(r):
            return False
    return True


def verify_pre_fold_exceptions(exceptions, *, min_d, max_d, words10_rows):
    require(words10_rows, "ten-letter pre-fold cycle library")
    potential_cap = CAP - Fraction(1, max_d)
    grid = sorted({Fraction(a, 1 << s) for a in range(min_d, max_d + 1)
                   for s in range(5) if Fraction(a, 1 << s) <= max_d})
    grid_set = set(grid)
    for cell in exceptions:
        require(len(cell) == 9 and tuple(sorted(cell)) == cell, "sorted nine-period exception")
        periods = [Fraction(x, 16) for x in cell]
        # p_0 < min_d and p_8 < 14 rules out p_9 -> 2*p_1 tightening; p_0 < p_1 and 2*p_0 == p_8
        # with non-integer p_0 uniquely identifies (2*p_0, v) -> p_0 as the final fold.
        require(periods[0].denominator != 1 and periods[0] < min_d
                and periods[0] < periods[1] and 2 * periods[0] == periods[8]
                and periods[8] < 14, "unique untightened final fold")
        base9 = periods[1:] + [2 * periods[0]]
        base_potential = sum(Fraction(1, q) for q in base9)
        for v in grid:
            if v < 2 * periods[0]:
                continue
            q10 = tuple(sorted(base9 + [v]))
            no_prior_fold = (
                all(q.denominator == 1 and min_d <= q <= max_d for q in q10)
                and base_potential + Fraction(1, v) <= CAP
            )
            with_prior_fold = any(
                v <= 2 * q_star <= max_d and (2 * q_star) in grid_set
                and base_potential + Fraction(1, v) - Fraction(1, 2 * q_star) <= potential_cap
                for q_star in set(q10)
            )
            if not (no_prior_fold or with_prior_fold):
                continue
            gap_matrix = []
            for q in q10:
                x16 = int(16 * q)
                row = []
                for k, h in enumerate(STEPS16):
                    if k == 0 and (x16 % 16 != 0 or x16 < min_d * 16):
                        row.append(None)
                    elif h * x16 > 16 * max_d:
                        row.append(None)
                    else:
                        row.append(max(min_d, 1 + (h * x16 - 1) // 16))
                gap_matrix.append(row)
            require(any(rows10_cover(rows, gap_matrix) for rows in words10_rows),
                    f"ten-letter pre-fold schedule for {cell} at v = {v}")


def verify_bounded_minimum():
    pairs_7_83 = set()
    pairs_9_99 = set()
    pairs_11_119 = set()
    boxes_13_278 = set()
    boxes_33_650 = set()
    boxes_66 = set()
    boxes_118 = set()
    words10_rows = []

    seen = set()
    for name in ("k_visits_13_large.txt.gz", "k_visits_12_bounded.txt.gz", "k_visits_11_bounded.txt.gz"):
        with gzip.open(DATA / name, "rt", encoding="ascii") as source:
            for line in source:
                record = line.strip()
                if not record or record in seen:
                    continue
                seen.add(record)
                if not record.startswith("[") and "J" in record:
                    words10_rows.append(cyclic_gap_rows10(record))
                    continue
                rows = record_rows64(record)

                for min_d, max_d, dest in ((7, 83, pairs_7_83), (9, 99, pairs_9_99), (11, 119, pairs_11_119)):
                    p = exact_pairs16(rows, min_d=min_d, max_d=max_d)
                    if max(x for pair in p for x in pair) <= 18 * 16:
                        dest.add(p)

                b13 = bounded_box(rows, grid=32, min_d=13, max_d=278, steps_count=6)
                if b13[-1] <= 18 * 32:
                    boxes_13_278.add(b13)

                b33 = bounded_box(rows, grid=64, min_d=33, max_d=650, steps_count=7)
                if b33[-1] <= 18 * 64:
                    boxes_33_650.add(b33)

                u66 = unbounded_box(rows, min_d=66)
                if u66[-1] <= 18 * 32:
                    boxes_66.add(u66)

                u118 = unbounded_box(rows, min_d=118)
                if u118[-1] <= 18 * 32:
                    boxes_118.add(u118)

    verify_pre_fold_exceptions(EXCEPTIONS_7_83, min_d=7, max_d=83, words10_rows=words10_rows)
    verify_pre_fold_exceptions(EXCEPTIONS_9_99, min_d=9, max_d=99, words10_rows=words10_rows)

    with tempfile.TemporaryDirectory() as temp:
        binary = Path(temp) / "check-eleven-grids"
        subprocess.run(["c++", "-O3", "-std=c++17", str(HERE / "check_k_visits_13_grid.cpp"),
                        "-o", str(binary)], check=True)

        for flag, pair_set, exceptions in (
            ("--bounded-7-83", pairs_7_83, EXCEPTIONS_7_83),
            ("--bounded-9-99", pairs_9_99, EXCEPTIONS_9_99),
            ("--bounded-11-119", pairs_11_119, ()),
        ):
            ex_text = "".join("E " + " ".join(map(str, pt)) + "\n" for pt in exceptions)
            wit_text = "".join(" ".join(f"{b2} {b1}" for b2, b1 in row) + "\n" for row in sorted(pair_set))
            subprocess.run([str(binary), flag], input=ex_text + wit_text, text=True, check=True)

        for flag, box_set in (
            ("--bounded-13-278", boxes_13_278),
            ("--bounded-33-650", boxes_33_650),
            ("--unbounded-66", boxes_66),
            ("--unbounded-118", boxes_118),
        ):
            text = "".join(" ".join(map(str, box)) + "\n" for box in sorted(box_set))
            subprocess.run([str(binary), flag], input=text, text=True, check=True)


if __name__ == "__main__":
    verify_bounded_minimum()
