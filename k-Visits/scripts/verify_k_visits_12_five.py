#!/usr/bin/env python3
"""Verify the bounded and absorbing minimum-five prefixes for twelve visits."""
import json
from fractions import Fraction
from pathlib import Path

from verify_k_visits_14_five import ABSORPTION_ROOTS, truncate
from verify_k_visits_15 import HERE as PREVIOUS_DATA, prefixes
from verify_k_visits_15_four import finite_vector
from verify_k_visits_30 import classify, require
from verify_k_visits_below_30 import FIVE, FOUR, check_crossings, cyclic_gaps, target

QUOTA = 12
CAP = target(QUOTA)


def verify_five_prefixes():
    data = json.loads(Path(__file__).with_name("k_visits_12_min5.json").read_text())
    previous = json.loads((PREVIOUS_DATA / "k_visits_13_min5.json").read_text())
    periodic = json.loads((PREVIOUS_DATA / "k_visits_15_min5.json").read_text())
    require(CAP - Fraction(1, 28) < FOUR, "bounded prefix potential")
    require(CAP - FIVE == Fraction(1, 120) and 7 * QUOTA + 1 <= 120,
            "tail after a finite seven-task core")
    for n in range(6, 10):
        vectors = [cyclic_gaps(word, n) for word in periodic["cycles"][str(n)]]
        if n == 7:
            words = [truncate(word, QUOTA) for word in previous["seven_task_words"]]
            words.append(data["seven_task_word"])
            vectors.extend(finite_vector(word, n, QUOTA, auxiliary=()) for word in words)
        check_crossings(n, vectors, cap=CAP, threshold=FIVE, limit=28,
                        minimum=7 if n == 9 else 5, fix_minimum=False)
    roots = prefixes(data["roots"])
    require(roots.keys() == ABSORPTION_ROOTS, "minimum-five absorption roots")
    bounds = dict.fromkeys((1, 4, 5), target(13))
    for root, tree in roots.items():
        classify(prefixes(tree), cap=CAP, quota=QUOTA, bounds=bounds,
                 root=root, lower=root[-1])


if __name__ == "__main__":
    verify_five_prefixes()
    print("Verified bounded and absorbing minimum-five prefixes at k = 12.")
