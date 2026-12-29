#!/usr/bin/env python3
"""Replay the exact 14-visit threshold, including the endpoint classification."""
import json
from fractions import Fraction
from math import ceil
from pathlib import Path

from verify_k_visits_14_five import verify_minimum_five
from verify_k_visits_14_four import verify_minimum_four
from verify_k_visits_30 import GENERAL, check_word, classify, density, require
from verify_k_visits_below_30 import target

QUOTA = 14
CAP = target(QUOTA)
CLOSED = target(15)
HERE = Path(__file__).resolve().parent
DATA = Path(__file__).resolve().parents[2] / "data" / "sharp_threshold"


def check_short_cores():
    def remaining(*deadlines):
        return CAP - density(deadlines)

    require(CAP == Fraction(73, 84) and CAP - CLOSED == Fraction(1, 812),
            "endpoint and previous closed bound")
    b = 28
    m = QUOTA // 2
    h = QUOTA - m
    prefix = "ABCA" * m
    # X and Y in the proof are the fourth and fifth letters of the checker.
    word = prefix + "DBCED" + "BCD" * (h - 1) + "D" * (m - 1) + "E" * (QUOTA - 1)
    check_word(word, (3, 4, 4, b + 1, 2 * b), cyclic=False, quota=QUOTA)
    require(b >= ceil(Fraction(3 * QUOTA + 1, 2)) and 5 * QUOTA + 1 <= 3 * b,
            "exceptional prefixes and the third tail task")

    for core, cycle in [((2, 5, 6), "ABAC"), ((3, 3, 5), "ABC")]:
        check_word(cycle, core, cyclic=True)
        require(remaining(*core) == Fraction(1, 420) and 3 * QUOTA + 1 <= 420,
                "three-task core followed by consecutive blocks")
    require(4 * remaining(3, 3) < GENERAL, "two threes without five")
    require(Fraction(7, 3) * remaining(2) < CLOSED, "minimum two without three or five")
    check_word("ABAC", (2, 5, 7), cyclic=True)
    require((2 * QUOTA + 1) * remaining(2, 5, 7) <= 1, "released odd days")
    require(5 * remaining(2, 5) < CLOSED, "multiples of four without eleven")

    def check_blocks(core, first, stop, cycle):
        require(ceil(1 / remaining(*core)) == first, "first possible tail deadline")
        for deadline in range(first, stop):
            tasks = (*core, deadline)
            check_word(cycle, tasks, cyclic=True)
            require((QUOTA * len(tasks) + 1) * remaining(*tasks) <= 1, "block start")

    check_blocks((2, 5, 11), 13, 16, "ABACABAD")
    require(11 * remaining(2, 5, 11) < CLOSED, "multiples of eight without 23")
    check_blocks((2, 5, 11, 23), 29, 32, "ABACABADABACABAE")
    require(Fraction(47, 2) * remaining(2, 5, 11, 23) < GENERAL, "multiples of sixteen")


def check_rounding():
    factor = Fraction(8, 5)
    excess = {}
    for d in range(6, 16):
        if d == 7:
            continue
        loss = Fraction(1, 2 * d // 3) - factor / d
        if loss > 0:
            excess[d] = loss
    require(excess == {10: Fraction(1, 150), 13: Fraction(1, 520)}, "rounding losses")
    # For d >= 16, (2d-2)/3 >= 5d/8, by 16d-16 >= 15d.
    budget = CAP - Fraction(1, 3)
    slack = CAP - factor * budget
    require(slack == Fraction(1, 84) and int(13 * budget) == 6, "available rounding budget")
    require(6 * excess[13] < slack and excess[10] + 2 * excess[13] < slack,
            "ordinary minimum-three tails")


def check_single_three():
    # The remaining labels are sorted among themselves. They may have a smaller
    # deadline than a designated root label, for example a six after (3,7).
    roots = {(3, 4): 5, (3, 5): 5, (3, 7): 6,
             (3, 10, 10): 6, (3, 10, 13, 13, 13): 6}
    bounds = {1: CLOSED, 4: CAP, 5: CAP}
    data = json.loads((DATA / "k_visits_14_min3.json").read_text())
    total = 0
    for root, lower in roots.items():
        tree = data.pop(",".join(map(str, root)))
        records = {tuple(map(int, key.split(","))): record for key, record in tree.items()}
        counts = classify(records, cap=CAP, quota=QUOTA, bounds=bounds,
                          root=root, lower=lower)
        total += sum(counts.values())
    require(not data, "unexpected minimum-three class")
    return total


def verify():
    check_short_cores()
    check_rounding()
    verify_minimum_four()
    verify_minimum_five()
    counts = check_single_three()
    print(f"Verified k = {QUOTA} at {CAP}, including {counts} minimum-three nodes, "
          "all remaining minima and the unique endpoint obstruction (3,4,4,28).")


if __name__ == "__main__":
    verify()
