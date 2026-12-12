#!/usr/bin/env python3
"""Check the bounded and absorbing minimum-five prefixes for 13 visits."""
from fractions import Fraction

from minimum_five_prefixes import load_certificate, verify_prefixes
from verify_k_visits_30 import check_word, require
from verify_k_visits_below_30 import FIVE, target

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
    require(CAP - FIVE == Fraction(1, 150) and 7 * QUOTA + 1 <= 150,
            "contiguous tail after finite seven-task prefix")
    data = load_certificate(QUOTA)
    vectors = [finite_gaps(word) for word in data["seven_task_words"]]
    verify_prefixes(QUOTA, data, seven_vectors=vectors)


if __name__ == "__main__":
    verify_five_prefixes()
    print("Verified bounded and absorbing minimum-five prefixes at k = 13.")
