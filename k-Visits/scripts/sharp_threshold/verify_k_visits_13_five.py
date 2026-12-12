#!/usr/bin/env python3
"""Check the bounded and absorbing minimum-five prefixes for 13 visits."""
import json
from fractions import Fraction
from pathlib import Path

from verify_k_visits_14_five import ABSORPTION_ROOTS
from verify_k_visits_15 import HERE as PREVIOUS_DATA, prefixes
from verify_k_visits_30 import check_word, classify, require
from verify_k_visits_below_30 import FIVE, FOUR, check_crossings, cyclic_gaps, target

QUOTA = 13
CAP = target(QUOTA)


def finite_gaps(word):
    gaps = []
    for letter in "ABCDEFG":
        visits = [t for t, ch in enumerate(word, 1) if ch == letter]
        require(len(visits) == QUOTA, "seven-task finite quota")
        gaps.append(max(t - s for s, t in zip([0] + visits, visits)))
    check_word(word, gaps, cyclic=False, quota=QUOTA)
    return sorted(gaps)


def verify_five_prefixes():
    data = json.loads(Path(__file__).with_name("k_visits_13_min5.json").read_text())
    periodic = json.loads((PREVIOUS_DATA / "k_visits_15_min5.json").read_text())
    require(CAP - Fraction(1, 28) < FOUR, "bounded prefix potential")
    require(CAP - FIVE == Fraction(1, 150) and 7 * QUOTA + 1 <= 150,
            "contiguous tail after finite seven-task prefix")
    for n in range(6, 10):
        vectors = [cyclic_gaps(word, n) for word in periodic["cycles"][str(n)]]
        if n == 7:
            vectors.extend(finite_gaps(word) for word in data["seven_task_words"])
        check_crossings(n, vectors, cap=CAP, threshold=FIVE, limit=28,
                        minimum=7 if n == 9 else 5, fix_minimum=False)

    roots = prefixes(data["roots"])
    require(roots.keys() == ABSORPTION_ROOTS, "minimum-five absorption roots")
    bounds = dict.fromkeys((1, 4, 5), target(14))
    for root, tree in roots.items():
        classify(prefixes(tree), cap=CAP, quota=QUOTA, bounds=bounds,
                 root=root, lower=root[-1])


if __name__ == "__main__":
    verify_five_prefixes()
    print("Verified bounded and absorbing minimum-five prefixes at k = 13.")
