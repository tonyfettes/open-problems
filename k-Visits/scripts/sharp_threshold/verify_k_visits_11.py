#!/usr/bin/env python3
"""Replay the eleven-visit threshold and its unique endpoint obstruction."""
from collections import Counter
import json
from fractions import Fraction
from math import ceil, floor
from pathlib import Path

from verify_k_visits_11_five import verify_five_prefixes
from verify_k_visits_11_four import verify_minimum_four
from verify_k_visits_11_mid import verify_bounded_minimum
from verify_k_visits_11_three import check_single_three

from verify_k_visits_30 import GENERAL, check_word, density, finite_stream_cutoff, require

CAP = Fraction(37, 42)
CLOSED = Fraction(7, 8)
QUOTA = 11


def retire_stream(cycle, core):
    counts = Counter()
    labels = "ABCDEFGHI"[:len(core)]
    retained = []
    index = 0
    while any(counts[label] < QUOTA for label in labels):
        char = cycle[index % len(cycle)]
        if char in labels and counts[char] < QUOTA:
            retained.append(char)
            counts[char] += 1
        else:
            retained.append("*")
        index += 1
    return "".join(retained).rstrip("*")


def check_short_cores():
    def spare(*core):
        return CAP - density(core)

    def released_odds(core, cycle):
        check_word(cycle, core, cyclic=True)
        require(cycle[::2] == "A" * (len(cycle) // 2), "odd days for the two")
        require((2 * QUOTA + 1) * spare(*core) <= 1, "released odd-day blocks")

    require(CAP - CLOSED == Fraction(1, 168), "previous closed bound")
    require(density((3, 3, 4)) > CAP and 4 * spare(3, 3) < CLOSED,
            "two threes without five")
    check_word("ABC", (3, 3, 5), cyclic=True)
    require((3 * QUOTA + 1) * spare(3, 3, 5) <= 1, "tail after two threes and five")

    # Without a three or five, put the two on odd days; at most two sevens fit.
    require(density((2, 7, 7, 7)) > CAP, "at most two sevens after two")
    require([d for d in range(4, 19) if d not in (5, 7) and 4 * d > 9 * (d // 2)] == []
            and Fraction(9, 4) * spare(2) + Fraction(1, 84) < CLOSED
            and Fraction(9, 4) * spare(2) + Fraction(2, 84) == CAP
            and [d for d in range(4, 19) if d not in (5, 7) and 4 * d == 9 * (d // 2)] == [9]
            and (9 * spare(2, 7, 7)).denominator != 1,
            "strict even-day density for integer multisets")
    for e in (6, 7):
        released_odds((2, 5, e), "ABAC")

    require([d for d in range(8, 36) if d not in (10, 11, 15) and 4 * d > 19 * (d // 4)] == []
            and Fraction(19, 4) * spare(2, 5) < CLOSED
            and Fraction(19, 4) * spare(2, 5) + Fraction(1, 60) < CAP,
            "multiples of four with at most one fifteen")
    r15 = spare(2, 5, 15, 15)
    require(ceil(1 / r15) == 21, "first deadline after two fifteens")
    for e in (21, 22, 23):
        released_odds((2, 5, 15, 15, e), "ABACABADABAE")
    check_word("ABACABADABA*", (2, 5, 15, 15), cyclic=True)
    require(Fraction(35, 2) * r15 <= GENERAL, "multiples of twelve from deadline 24")

    r10 = spare(2, 5, 10)
    require(ceil(1 / r10) == 13, "first deadline after ten")
    for e in range(13, 24):
        released_odds((2, 5, 10, e), "ABACABAD")
    require(Fraction(31, 3) * r10 < CLOSED, "multiples of eight from deadline 24")

    r11 = spare(2, 5, 11)
    require(ceil(1 / r11) == 12, "first deadline after eleven")
    for e in range(12, 22):
        released_odds((2, 5, 11, e), "ABACABAD")
    w11 = retire_stream("ABACABA*", (2, 5, 11))
    require(finite_stream_cutoff((2, 5, 11), w11, QUOTA, 12, r11, CLOSED) == 22,
            "finite stream after (2, 5, 11) from deadline 23")
    r22 = spare(2, 5, 11, 22)
    w22 = retire_stream("ABACABADABACABA*", (2, 5, 11, 22))
    require(ceil(1 / r22) == 23
            and finite_stream_cutoff((2, 5, 11, 22), w22, QUOTA, 23, r22, CLOSED) == 22,
            "finite stream after (2, 5, 11, 22)")

    b = 21
    require(CAP == GENERAL + Fraction(1, b) and b == 2 * QUOTA - QUOTA % 2, "endpoint")
    m, h = QUOTA // 2, QUOTA - QUOTA // 2
    word = "AABC" * m + "A" + "DBCED" + "BCD" * (h - 1) + "D" * (m - 1) + "E" * (QUOTA - 1)
    check_word(word, (3, 4, 4, b + 1, 2 * b), cyclic=False, quota=QUOTA)
    require(b >= ceil(Fraction(3 * QUOTA + 1, 2)) and 3 * QUOTA + 1 <= 2 * b
            and 5 * QUOTA + 1 <= 3 * b, "exceptional prefixes and their tail")
    require(b > 2 * 10 and GENERAL + Fraction(1, 20) - CAP == Fraction(1, 420),
            "closed bound and interval for ten visits")


def check_medium_tail():
    spare = CAP - Fraction(13, 15)
    require(spare == Fraction(1, 70), "tail at the minimum-five crossing")
    for a in range(5, 13):
        opening = 1 + ceil(a * (1 - CAP))
        det_first = a * max(2, QUOTA + 2 - opening)
        exp_first = max(2 * a, floor(a * (QUOTA - a + a * CAP) + Fraction(a + 1, 2)))
        first = min(det_first, exp_first)
        bound = 66 if a <= 6 else (84 if a <= 8 else (100 if a <= 10 else 120))
        require(first <= bound, "first released date")
    require(66 <= 70 and 6 * QUOTA <= 70,
            "consecutive released blocks for minimum five and six")

    require(12 * 180 * spare / (180 - 120) == Fraction(18, 35) < GENERAL,
            "all tail deadlines at least 180")
    rest1 = spare - Fraction(1, 180)
    require(5 * 12 <= 70
            and 24 * 240 * rest1 / (240 - 132) == Fraction(88, 189) < GENERAL,
            "second tail deadline at least 240")
    rest2 = rest1 - Fraction(1, 240)
    require(132 <= 140 and ceil(1 / rest2) == 220
            and 36 * 220 * rest2 / (220 - 144) == Fraction(253, 532) < GENERAL,
            "remaining tail after serving two tasks mod five")
    rest_bounded = spare - Fraction(1, 119)
    require(rest_bounded == Fraction(1, 170)
            and 12 * 170 * rest_bounded / (170 - 120) == Fraction(6, 25) < GENERAL,
            "remaining tail after the bounded periodic cores")


def verify_large_minimum():
    def ceil_frac(value):
        return -(-value.numerator // value.denominator)

    q = Fraction(9, 8)
    x = (q - 1) / (q + 1)
    require((q - 1) * CAP + q / 147 < 2 * (x + x**3 / 3), "bucket rate from 147")

    for a in range(13, 147):
        opening = 1 + ceil(a * (1 - CAP))
        det_first = a if opening >= QUOTA + 1 else a * max(2, QUOTA + 2 - opening)
        exp_first = max(2 * a, floor(a * (QUOTA - a + a * CAP) + Fraction(a + 1, 2)))
        first = min(det_first, exp_first)
        if a <= 32:
            bounded_cap, spare = 278, CAP - Fraction(131, 150)
        elif a <= 65:
            bounded_cap, spare = 650, CAP - Fraction(131, 150)
        elif a <= 117:
            bounded_cap, spare = 650, CAP - Fraction(7, 8)
        else:
            bounded_cap, spare = 650, CAP - Fraction(4049, 4620)

        def peel(modulus, used, budget, lower):
            lower = max(lower, bounded_cap + 1, ceil_frac(Fraction(used + 1) / spare))
            if budget <= 0:
                return True
            lower = max(lower, ceil_frac(1 / budget))
            origin = first + used * a
            shift = max((origin + a - 1) * (modulus - used) - a,
                        (a - 1) * (modulus - used) + a * (used * (modulus - used - 1) + modulus - 1))
            if (modulus - used) * lower > shift and lower >= origin:
                v1 = 1 + (((lower - origin) // a) * (modulus - used)) // modulus
                v2 = (((lower // a) * (modulus - used) - used * (modulus - used - 1))) // modulus
                if min(v1, v2) >= 1:
                    if Fraction(a * modulus * lower, (modulus - used) * lower - shift) * budget <= CLOSED:
                        return True
            if used + 1 >= modulus or used >= 7 or origin > lower or modulus * a > lower:
                return False
            denom = CLOSED * (modulus - used) - a * modulus * budget
            if denom <= 0:
                return False
            cutoff = max(lower + 1, ceil_frac(CLOSED * shift / denom) + 1)
            return peel(modulus, used + 1, budget - Fraction(1, cutoff - 1), lower)

        require(any(peel(modulus, 0, spare, bounded_cap + 1) for modulus in range(1, 16)),
                f"sparse tail on the released stream at minimum {a}")


if __name__ == "__main__":
    check_short_cores()
    check_medium_tail()
    verify_large_minimum()
    verify_minimum_four()
    verify_five_prefixes()
    data = Path(__file__).resolve().parents[2] / "data" / "sharp_threshold"
    base13 = json.loads((data / "k_visits_13_min3.json").read_text())
    delta12 = json.loads((data / "k_visits_12_min3_delta.json").read_text())
    delta11 = json.loads((data / "k_visits_11_min3_delta.json").read_text())
    counts = check_single_three(base13, delta12, delta11)
    require(sum(counts.values()) == 27750, "single-three certificate size")
    verify_bounded_minimum()
    print(f"Verified k = 11 at {CAP}, including {sum(counts.values())} single-three nodes "
          "and the unique endpoint obstruction (3,4,4,21).")
