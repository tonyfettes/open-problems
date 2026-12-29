#!/usr/bin/env python3
"""Verify the finite certificates and arithmetic for the extension below 30."""
from fractions import Fraction
from math import ceil
from pathlib import Path
import json

from verify_k_visits_30 import GENERAL, CAP as FOUR, check_word, classify, density, require

FIVE = Fraction(13, 15)
HERE = Path(__file__).resolve().parent
DATA = Path(__file__).resolve().parents[2] / "data" / "sharp_threshold"
BANDS = [(16, 19), (20, 23), (24, 29)]


def target(k):
    return GENERAL + Fraction(1, 2 * k - k % 2)


def check_reductions(k):
    cap = target(k)
    b = 2 * k - k % 2
    require(cap <= FIVE, "minimum five")
    # The three inequalities in the finite-prefix proof for (2,3) and (3,4,4).
    require(b >= ceil(Fraction(3 * k + 1, 2)), "three-task boundary")
    require(Fraction(3 * k + 2, 2 * b) <= GENERAL, "late first tail")
    require(Fraction(1, b) - Fraction(1, 3 * k + 1) <= Fraction(5, 20 * k + 6),
            "second tail after the four-task construction")

    # Each call on a transformed finite instance of density < cap removes a task.
    require((cap - density([2])) * Fraction(7, 3) < cap, "2 without 3 or 5")
    require(cap < density([2, 5, 6]), "extra short deadline after 2,5")
    check_word("ABAC", (2, 5, 7), cyclic=True)
    require((2 * k + 1) * (cap - density([2, 5, 7])) <= 1, "2,5,7 tail")
    require(5 * (cap - density([2, 5])) <= GENERAL, "2,5 without 7 or 11")
    spare = cap - density([2, 5, 11])
    require(13 * spare < 1 and Fraction(23, 2) * spare < cap, "2,5,11 tail")
    for last in (14, 15):
        core = (2, 5, 11, last)
        check_word("ABACABAD", core, cyclic=True)
        require((4 * k + 1) * (cap - density(core)) <= 1, "four-task core tail")

    require(density([3, 3, 5]) > cap and 4 * (cap - density([3, 3])) <= GENERAL,
            "two threes")
    excess = cap - FOUR
    require((4 * k + 1) * excess <= 1, "retired four")
    require(ceil(1 / excess) >= 4 * k + 5, "first task after the crossing")
    require(ceil(2 / excess) >= 2 * (4 * k - 3), "dyadic initial wait")
    require(4 * k - 3 >= 16 and 64 * excess < 1, "dyadic periods and load")


def cyclic_gaps(word, size):
    labels = {chr(ord("A") + i) for i in range(size)}
    require(set(word) == labels, "incorrect alphabet for periodic schedule")
    result = []
    for label in labels:
        visits = [i for i, c in enumerate(word) if c == label]
        successors = visits[1:] + [len(word) + visits[0]]
        result.append(max(b - a for a, b in zip(visits, successors)))
    return sorted(result)


def check_crossings(size, vectors, *, cap, threshold, limit, minimum, fix_minimum):
    """Cover all first-crossing prefixes of this size and deadline range."""
    # Bit i represents one checked cycle. Rows test a sorted gap vector
    # against the deadline at one position, with a single bit intersection.
    allowed = [[0] * (limit + 1) for _ in range(size)]
    for i, gaps in enumerate(vectors):
        for j, gap in enumerate(gaps):
            if gap <= limit:
                allowed[j][gap] |= 1 << i
    for row in allowed:
        for d in range(1, limit + 1):
            row[d] |= row[d - 1]

    def visit(pos, previous, used, candidates):
        left = size - pos
        if not left:
            require(used <= threshold or used > cap or candidates, "uncovered first crossing")
            return
        if used > threshold:
            return
        room = cap - used
        bounds = [max(previous, ceil(j / room)) for j in range(1, left + 1)]
        if bounds[-1] > limit:
            return
        common = candidates
        for offset, d in enumerate(bounds):
            common &= allowed[pos + offset][d]
        if common:
            return
        upper = limit
        if used < threshold:
            upper = min(limit, ceil(left / (threshold - used)) - 1)
        for d in range(bounds[0], upper + 1):
            visit(pos + 1, d, used + Fraction(1, d), candidates & allowed[pos][d])

    if fix_minimum:
        visit(1, minimum, Fraction(1, minimum), allowed[0][minimum])
    else:
        visit(0, minimum, Fraction(0), (1 << len(vectors)) - 1)


if __name__ == "__main__":
    cycles = json.loads((DATA / "k_visits_four_cycles.json").read_text())
    gaps = {n: [cyclic_gaps(w, n) for w in cycles[str(n)]] for n in range(5, 9)}
    for low, high in BANDS:
        caps = {k: target(k) for k in range(low, high + 1)}
        data = json.loads((DATA / f"k_visits_{low}_{high}.json").read_text())
        nodes = {tuple(map(int, key.split(","))): value for key, value in data.items()}
        counts = classify(nodes, cap=caps[low], quota=high, bounds={1: FOUR, 4: FOUR, 5: FIVE},
                          quota_caps=caps)
        for k in caps:
            check_reductions(k)
            for size, vectors in gaps.items():
                check_crossings(size, vectors, cap=target(k), threshold=FOUR, limit=4 * k,
                                minimum=4, fix_minimum=True)
        print(f"Verified k = {low}..{high}: {sum(counts.values())} minimum-three nodes, "
              f"all bounded minimum-four crossings, and the arithmetic reductions.")
