#!/usr/bin/env python3
"""
Exact rational verifier for Theorem 1 (theta_k = 5/6 + Theta(1/k))
and Corollary 2 in k_visits_theta.md.
Uses only Python standard library and exact Fraction arithmetic.
"""

from fractions import Fraction
from math import ceil, inf

EPS = Fraction(1, 2500)
FIVE_SIXTHS = Fraction(5, 6)
SEVENTEEN_TWENTIETHS = Fraction(17, 20)


def check_core_template(P: int, core_specs: list[tuple[int, list[int]]]) -> list[int]:
    """
    Verify pairwise disjointness and cyclic max-gap <= d for every core job
    (1-indexed positions in 1..P), and return the sorted 1-indexed free slots.
    """
    used = set()
    for d, pos in core_specs:
        pos = sorted(pos)
        assert pos and pos[0] >= 1 and pos[-1] <= P
        assert len(pos) == len(set(pos))
        for x in pos:
            assert x not in used, f"collision at slot {x}"
            used.add(x)
        gaps = [pos[i + 1] - pos[i] for i in range(len(pos) - 1)] + [pos[0] + P - pos[-1]]
        assert max(gaps) <= d, f"gap {max(gaps)} > {d} for positions {pos} mod {P}"
    return [t for t in range(1, P + 1) if t not in used]


def max_ratio_over_all_d(P: int, free_slots: list[int], d_min: int,
                         exclude: set[int] = frozenset()) -> tuple[Fraction | float, int]:
    """Compute the exact supremum and an admissible deadline attaining it.

    In each residue class w(d+P) = w(d)+F. The minimum window count is
    at most its average d*F/P, so d/w(d) is nonincreasing in that class.
    A window with no free slots has infinite ratio.
    """
    assert P > 0 and d_min >= 1
    best, worst_d = Fraction(0), d_min
    for first in range(d_min, d_min + P):
        d = first
        while d in exclude:
            d += P
        count = w_single(P, free_slots, d)
        if not count:
            return inf, d
        ratio = Fraction(d, count)
        if ratio > best:
            best, worst_d = ratio, d
    return best, worst_d


def w_single(P: int, free_slots: list[int], d: int) -> int:
    F = len(free_slots)
    free_set = set(free_slots)
    dbl = [1 if ((t - 1) % P) + 1 in free_set else 0 for t in range(1, 2 * P + 1)]
    pref = [0] * (2 * P + 1)
    for i in range(2 * P):
        pref[i + 1] = pref[i] + dbl[i]
    q, r = divmod(d, P)
    if r == 0:
        return q * F
    return q * F + min(pref[i + r] - pref[i] for i in range(P))


def verify_isolation(eps):
    def tail_min(base):
        return ceil(1 / (base + eps))

    # Case 1: d1 >= 4
    assert FIVE_SIXTHS + eps < SEVENTEEN_TWENTIETHS
    print("[OK] Case 1 (d1 >= 4): < 17/20")

    # Case 2b: d1 = 2, d2 >= 4
    assert Fraction(1, 3) + eps < Fraction(2, 5)
    assert max_ratio_over_all_d(2, [2], 4, {5})[0] == Fraction(7, 3)
    assert Fraction(7, 3) * (Fraction(1, 3) + eps) < FIVE_SIXTHS
    assert Fraction(1, 2) + Fraction(7, 3) * (Fraction(2, 15) + eps) < FIVE_SIXTHS
    print("[OK] Case 2b (d1 = 2, d2 >= 4)")

    # Case 3a: d1 = 3, d2 = 3
    assert Fraction(1, 6) + eps < Fraction(1, 5)
    assert max_ratio_over_all_d(3, [3], 6)[0] == 4
    assert 4 * (Fraction(1, 6) + eps) < FIVE_SIXTHS
    print("[OK] Case 3a (d1 = 3, d2 = 3)")

    # Case 3c: {3, 4, 5}, P = 10
    free_3c = check_core_template(10, [
        (3, [1, 4, 7, 8]),
        (4, [2, 6, 9]),
        (5, [5, 10]),
    ])
    assert free_3c == [3]
    assert Fraction(1, 20) + eps < Fraction(1, 19)
    R_3c, d_3c = max_ratio_over_all_d(10, free_3c, 20)
    assert (R_3c, d_3c) == (Fraction(29, 2), 29)
    assert R_3c * (Fraction(1, 20) + eps) < FIVE_SIXTHS
    print(f"[OK] Case 3c ({{3,4,5}}, P=10): max_ratio={R_3c} at d={d_3c}")

    # Case 3d: {3, 4}, P = 8, no 7
    free_3d = check_core_template(8, [
        (3, [1, 4, 7]),
        (4, [2, 6]),
    ])
    assert free_3d == [3, 5, 8]
    assert Fraction(1, 4) + eps < Fraction(3, 10)
    assert tail_min(Fraction(1, 20)) >= 20
    assert w_single(8, free_3d, 10) == 3
    R_3d_no710, _ = max_ratio_over_all_d(8, free_3d, 6, exclude={7, 10})
    R_3d_ge20, _ = max_ratio_over_all_d(8, free_3d, 20)
    assert R_3d_no710 == Fraction(13, 4) and R_3d_ge20 == Fraction(3, 1)
    assert Fraction(2, 3) + R_3d_ge20 * (Fraction(1, 20) + eps) < FIVE_SIXTHS
    assert Fraction(1, 3) + R_3d_no710 * (Fraction(3, 20) + eps) < FIVE_SIXTHS
    assert R_3d_no710 * (Fraction(1, 4) + eps) < FIVE_SIXTHS
    print(f"[OK] Case 3d ({{3,4}} no 7, P=8): R_no710={R_3d_no710}, R_ge20={R_3d_ge20}")

    # Case 3e: {3, 4, 7}, P = 16
    free_3e = check_core_template(16, [
        (3, [1, 4, 7, 9, 12, 15]),
        (4, [2, 6, 10, 14]),
        (7, [3, 8, 13]),
    ])
    assert free_3e == [5, 11, 16]
    assert Fraction(3, 28) + eps < Fraction(1, 9)
    R_3e_ge11, _ = max_ratio_over_all_d(16, free_3e, 11)
    assert R_3e_ge11 == Fraction(15, 2)
    assert R_3e_ge11 * (Fraction(3, 28) + eps) < FIVE_SIXTHS
    # Subcase with 10
    free_3e_10 = check_core_template(16, [
        (3, [1, 4, 7, 9, 12, 15]),
        (4, [2, 6, 10, 14]),
        (7, [3, 8, 13]),
        (10, [5, 11]),
    ])
    assert free_3e_10 == [16]
    residual_min = tail_min(Fraction(1, 140))
    R_3e_10, _ = max_ratio_over_all_d(16, free_3e_10, residual_min)
    if eps == EPS:
        assert (residual_min, R_3e_10) == (133, Fraction(143, 8))
    else:
        assert (residual_min, R_3e_10) == (115, Fraction(127, 7))
    assert R_3e_10 * (Fraction(1, 140) + eps) < FIVE_SIXTHS
    print(f"[OK] Case 3e ({{3,4,7}}, P=16): R_ge11={R_3e_ge11}, R_with10={R_3e_10}")

    # Case 3f: d2 >= 6, at most one 7
    assert max_ratio_over_all_d(3, [2, 3], 6, {7})[0] == Fraction(5, 3)
    assert w_single(3, [2, 3], 6) == w_single(3, [2, 3], 7) == 4
    assert Fraction(5, 3) * (Fraction(1, 2) + eps) + Fraction(1, 84) < SEVENTEEN_TWENTIETHS
    print("[OK] Case 3f (d2 >= 6, <=1 copy of 7): < 17/20")

    # Case 3g: {3, 7, 7}, P = 14
    free_3g = check_core_template(14, [
        (3, [1, 4, 7, 10, 13]),
        (7, [2, 9]),
        (7, [5, 12]),
    ])
    assert free_3g == [3, 6, 8, 11, 14]
    assert Fraction(3, 14) + eps < Fraction(2, 8)
    assert w_single(14, free_3g, 8) == 2
    R_3g_no8, _ = max_ratio_over_all_d(14, free_3g, 6, exclude={8})
    assert R_3g_no8 == Fraction(11, 3)
    assert R_3g_no8 * (Fraction(3, 14) + eps) < FIVE_SIXTHS
    single_eight = Fraction(1, 2) + R_3g_no8 * (Fraction(5, 56) + eps)
    assert single_eight <= FIVE_SIXTHS
    if eps == Fraction(1, 616):
        assert single_eight == FIVE_SIXTHS
    print(f"[OK] Case 3g ({{3,7,7}}, P=14): R_no8={R_3g_no8}")

    # Case 3h: d2 = 5, no 7
    assert max_ratio_over_all_d(3, [2, 3], 5, {7})[0] == Fraction(5, 3)
    assert Fraction(5, 3) * (Fraction(1, 2) + eps) - Fraction(1, 72) < FIVE_SIXTHS
    free_3h = check_core_template(14, [
        (3, [1, 4, 7, 10, 13]),
        (5, [2, 6, 11]),
    ])
    assert free_3h == [3, 5, 8, 9, 12, 14]
    R_3h, _ = max_ratio_over_all_d(14, free_3h, 5, exclude={6, 7, 9, 12})
    assert R_3h == Fraction(11, 4)
    assert R_3h * (Fraction(3, 10) + eps) < FIVE_SIXTHS
    print(f"[OK] Case 3h ({{3,5}} no 7, P=14): R={R_3h}")

    # Case 3i: {3, 5, 7}, P = 28
    base_3i = [
        (3, [1, 4, 7, 9, 12, 15, 18, 21, 23, 26]),
        (5, [2, 6, 11, 14, 19, 22, 27]),
        (7, [3, 10, 17, 24]),
    ]
    free_3i = check_core_template(28, base_3i)
    assert free_3i == [5, 8, 13, 16, 20, 25, 28]

    assert FIVE_SIXTHS + eps < min(Fraction(92, 105), Fraction(177, 210))

    # 3i-1: d4 = 7
    free_3i_7 = check_core_template(28, base_3i + [(7, [5, 8, 13, 20, 25, 28])])
    assert free_3i_7 == [16]
    after_seven = tail_min(Fraction(1, 70))
    assert after_seven == (69 if eps == EPS else 63)
    R_3i_7, _ = max_ratio_over_all_d(28, free_3i_7, after_seven)
    assert R_3i_7 == Fraction(83, 2)
    assert R_3i_7 * (Fraction(1, 70) + eps) < FIVE_SIXTHS

    # 3i-2: d4 = 8
    free_3i_8 = check_core_template(28, base_3i + [(8, [5, 13, 20, 28])])
    assert free_3i_8 == [8, 16, 25]
    after_eight = tail_min(Fraction(9, 280))
    assert after_eight == (31 if eps == EPS else 30)
    R_3i_8, _ = max_ratio_over_all_d(28, free_3i_8, after_eight)
    assert R_3i_8 == Fraction(38, 3)
    assert R_3i_8 * (Fraction(9, 280) + eps) < FIVE_SIXTHS

    # 3i-3: d4 in {9, 10}
    assert tail_min(Fraction(2, 35)) >= 18
    assert w_single(28, free_3i, 9) == 2 and w_single(28, free_3i, 10) == 2
    R_3i_ge18, _ = max_ratio_over_all_d(28, free_3i, 18)
    assert R_3i_ge18 <= 5
    assert Fraction(1, 2) + R_3i_ge18 * (Fraction(2, 35) + eps) < FIVE_SIXTHS

    # The original 1/2500 certificate used a separate split at 11.
    if eps == EPS:
        # 3i-4: d4 = 11
        assert w_single(28, free_3i, 11) == 2
        R_3i_ge15_no16, _ = max_ratio_over_all_d(28, free_3i, 15, exclude={16})
        assert R_3i_ge15_no16 <= 5
        assert Fraction(1, 2) + R_3i_ge15_no16 * (Fraction(51, 770) + eps) < FIVE_SIXTHS
        free_3i_11_16 = check_core_template(28, base_3i + [(11, [5, 16, 25]), (16, [13, 28])])
        assert free_3i_11_16 == [8, 20]
        assert Fraction(23, 6160) + eps < Fraction(1, 240)
        R_3i_11_16, _ = max_ratio_over_all_d(28, free_3i_11_16, 240)
        assert R_3i_11_16 == Fraction(89, 6)
        assert R_3i_11_16 * (Fraction(23, 6160) + eps) < FIVE_SIXTHS

    # A maximum gap of 11 serves either 11 or 12. The larger tail budget
    # comes from 12 and, after removing one more task, from 12 and 15.
    assert tail_min(Fraction(31, 420)) >= 14
    assert Fraction(31, 420) + eps < Fraction(2, 15)
    free_3i_12 = check_core_template(28, base_3i + [(11, [5, 16, 25])])
    assert free_3i_12 == [8, 13, 20, 28]
    R_3i_12_ge16, _ = max_ratio_over_all_d(28, free_3i_12, 16)
    assert R_3i_12_ge16 == Fraction(11, 1)
    assert R_3i_12_ge16 * (Fraction(31, 420) + eps) < FIVE_SIXTHS
    free_3i_12_14 = check_core_template(28, base_3i + [(11, [5, 16, 25]), (14, [8, 20, 28])])
    assert free_3i_12_14 == [13]
    R_3i_12_14, _ = max_ratio_over_all_d(28, free_3i_12_14, residual_min)
    assert R_3i_12_14 == Fraction(139, 4)
    assert R_3i_12_14 * (Fraction(1, 140) + eps) < FIVE_SIXTHS

    # 3i-6: d4 >= 13
    assert Fraction(11, 70) + eps < Fraction(3, 16)
    assert w_single(28, free_3i, 16) == 3
    R_3i_ge13_no16, _ = max_ratio_over_all_d(28, free_3i, 13, exclude={16})
    R_3i_two_16, _ = max_ratio_over_all_d(28, free_3i, after_eight)
    assert R_3i_ge13_no16 <= 5 and R_3i_two_16 == Fraction(32, 7)
    assert Fraction(2, 3) + R_3i_two_16 * (Fraction(9, 280) + eps) < FIVE_SIXTHS
    assert Fraction(1, 3) + R_3i_ge13_no16 * (Fraction(53, 560) + eps) < FIVE_SIXTHS
    assert R_3i_ge13_no16 * (Fraction(11, 70) + eps) < FIVE_SIXTHS
    print("[OK] Case 3i ({3,5,7}, P=28): all exceptional deadlines covered")



def verify_isolation_616():
    """All branches of the stronger 1/616 isolation result, including equality."""
    verify_isolation(Fraction(1, 616))


def verify_all():
    verify_isolation(EPS)
    verify_isolation_616()

    # Replay the corrected algebraic bound at both possible core sizes.
    for k in range(2, 1001):
        for s in (2, 3):
            threshold = Fraction(5, 5 * s * k + 6)
            assert threshold / (1 - s * k * threshold) == FIVE_SIXTHS
    print("[OK] Lemma 2 (finite termination) verified for k = 2..1000!")
    print("\nALL CHECKS PASSED!")


if __name__ == "__main__":
    verify_all()
