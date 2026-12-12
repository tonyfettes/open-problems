#!/usr/bin/env python3
"""Verify the bounded and absorbing minimum-five prefixes for twelve visits."""
from fractions import Fraction

from minimum_five_prefixes import load_certificate, verify_prefixes
from verify_k_visits_14_five import truncate
from verify_k_visits_15_four import finite_vector
from verify_k_visits_30 import require
from verify_k_visits_below_30 import FIVE, target

QUOTA = 12
CAP = target(QUOTA)


def verify_five_prefixes():
    require(CAP - FIVE == Fraction(1, 120) and 7 * QUOTA + 1 <= 120,
            "tail after a finite seven-task core")
    data = load_certificate(QUOTA)
    previous = load_certificate(13)
    words = [truncate(word, QUOTA) for word in previous["seven_task_words"]]
    words.append(data["seven_task_word"])
    vectors = [finite_vector(word, 7, QUOTA, auxiliary=()) for word in words]
    verify_prefixes(QUOTA, data, seven_vectors=vectors)


if __name__ == "__main__":
    verify_five_prefixes()
    print("Verified bounded and absorbing minimum-five prefixes at k = 12.")
