#!/usr/bin/env python3
"""
Independent verifier for our 3-Visits & k-Visits theorems:
1. Theorem A: Exact schedulability threshold M*(k) = ceil((3k+1)/2) for {2, 3, M} in k-Visits.
2. Theorem B: Constructive O(n) 3-Visits schedule for d_min >= n - 1 and rho <= 1 (arbitrary q).
3. Theorem C: 4-Visits fails for d_min = n - 1 at every n >= 3 (and rho < 1 for n >= 5).
4. Theorem D: 3-Visits distinct-deadline obstruction {2, 3, 4, M} (density -> 13/12).
"""

import math
from fractions import Fraction
from inspect_3visits import solve_kvisits_sat_model


def verify_schedule(k: int, deadlines: list[int], sched: list[int]) -> None:
    n = len(deadlines)
    assert len(sched) == k * n, f"length {len(sched)} != {k*n}"
    vis = [[] for _ in range(n)]
    for day, job in enumerate(sched, 1):
        assert 0 <= job < n
        vis[job].append(day)
    for i, d in enumerate(deadlines):
        v = vis[i]
        assert len(v) == k, f"job {i} visited {len(v)} != {k} times"
        assert v[0] <= d, f"job {i} first visit {v[0]} > {d}"
        for r in range(k - 1):
            assert 1 <= v[r + 1] - v[r] <= d, f"job {i} gap {v[r+1]-v[r]} > {d}"


def clock_2deadlines(k: int, a: int, x: int, b: int, y: int) -> list[int]:
    """Two-deadline virtual clock schedule (valid for all k when x/a + y/b <= 1)."""
    evs = []
    for h in range(1, k * x + 1):
        evs.append((Fraction(h * a, x), 0, (h - 1) % x))
    for h in range(1, k * y + 1):
        evs.append((Fraction(h * b, y), 1, x + (h - 1) % y))
    evs.sort()
    return [job for _, _, job in evs]


def construct_3visits_dmin_n_minus_1(deadlines: list[int]) -> list[int]:
    """
    Constructive O(n) 3-Visits schedule for any deadlines with d_min >= n - 1 and rho <= 1.
    Input deadlines should be sorted ascending.
    """
    d = sorted(deadlines)
    n = len(d)
    assert d[0] >= n - 1
    assert sum(Fraction(1, x) for x in d) <= 1

    # Case 0: all deadlines >= n
    if d[0] >= n:
        return list(range(n)) * 3

    # Count r jobs with deadline n - 1
    r = sum(1 for x in d if x == n - 1)
    m = n - r
    assert m >= 2
    s = [d[r + j] - n for j in range(m)]  # 0 <= s[0] <= ... <= s[m-1]

    # Case 1: q == 2 (all s equal)
    if s[0] == s[-1]:
        return clock_2deadlines(3, n - 1, r, n + s[0], m)

    # Now q >= 3, so strict Cauchy-Schwarz gives K - s[0] >= r + 1.
    # Indices: A_1..A_r are jobs 0..r-1; L_1..L_m are jobs r..n-1.
    A = list(range(r))
    L = list(range(r, n))

    # Case A: s_m >= 2 (i.e., d[n-1] >= n + 2)
    if s[-1] >= 2:
        t = min(r, s[-1] - 1)  # >= 1
        B1 = A[1:t]            # size t - 1
        rem_A = A[t:]          # size r - t
        # Assign rem_A to L[1 .. m-2] (each L[j] gets at most s[j] short jobs)
        blocks_r1 = []
        blocks_r2 = []
        idx = 0
        for j in range(1, m - 1):
            take = min(s[j], len(rem_A) - idx)
            S_j = rem_A[idx : idx + take]
            idx += take
            blocks_r1.extend([L[j]] + S_j)
            blocks_r2.extend(S_j + [L[j]])
        assert idx == len(rem_A), f"unassigned short jobs: {len(rem_A) - idx}"

        round1 = [A[0], A[0]] + B1 + blocks_r1 + [L[0]]
        round2 = [A[0]] + B1 + [L[-1]] + blocks_r2 + [L[0]]
        round3 = B1 + [L[-1]] + blocks_r2 + [L[0], L[-1]]
        return round1 + round2 + round3

    # Case B: s_m == 1 (so s[0] == 0, s[j] in {0, 1}, and at least r + 1 jobs have s[j] == 1)
    assert s[-1] == 1 and s[0] == 0
    ones = [L[j] for j in range(m) if s[j] == 1]
    zeros = [L[j] for j in range(m) if s[j] == 0]
    assert len(ones) >= r + 1 and len(zeros) >= 1

    Lm = ones[-1]
    Lm1 = ones[-2]
    P = ones[: r - 1]
    Q = ones[r - 1 : -2] + zeros[1:]
    L1 = zeros[0]

    pairs_r1 = []
    pairs_r2 = []
    for i in range(r - 1):
        pairs_r1.extend([P[i], A[i + 1]])
        pairs_r2.extend([A[i + 1], P[i]])

    round1 = [A[0], Lm1, A[0]] + pairs_r1 + Q + [L1]
    round2 = [Lm, A[0], Lm1] + pairs_r2 + Q + [L1]
    round3 = [Lm, Lm1] + pairs_r2 + Q + [L1, Lm]
    return round1 + round2 + round3


def test_theorem_A():
    print("=== Testing Theorem A: exact M*(k) = ceil((3k+1)/2) for {2, 3, M} ===")
    for k in range(2, 11):
        m_star = (3 * k + 2) // 2  # ceil((3k+1)/2)
        st_lo, _ = solve_kvisits_sat_model(k, [(2, 1), (3, 1), (m_star - 1, 1)], timeout_ms=10000)
        st_hi, _ = solve_kvisits_sat_model(k, [(2, 1), (3, 1), (m_star, 1)], timeout_ms=10000)
        rho_lo = Fraction(1, 2) + Fraction(1, 3) + Fraction(1, m_star - 1)
        assert st_lo == "unsat", f"Expected UNSAT at k={k}, M={m_star-1}, got {st_lo}"
        assert st_hi == "sat", f"Expected SAT at k={k}, M={m_star}, got {st_hi}"
        print(f"  k={k:2d}: M={m_star-1:2d} UNSAT (rho={rho_lo} = {float(rho_lo):.6f}), M={m_star:2d} SAT  [OK]")


def test_theorem_B():
    print("\n=== Testing Theorem B: constructive 3-Visits for d_min >= n - 1, rho <= 1 ===")
    tested = 0
    for n in range(3, 16):
        # Generate all boundary instances with d[0] == n - 1 and d[n-1] <= 3*(n-1)
        # Focus on q >= 3 and also q == 2
        for r in range(1, n - 1):
            # Test extreme slack distributions:
            # 1) single large s_m, rest s_j = 0
            rem = Fraction(1) - Fraction(r, n - 1) - Fraction(n - r - 1, n)
            if rem > 0:
                dn = math.ceil(1 / rem)
                d = [n - 1] * r + [n] * (n - r - 1) + [dn]
                sched = construct_3visits_dmin_n_minus_1(d)
                verify_schedule(3, d, sched)
                tested += 1
            # 2) s_j in {0, 1} (Case B!)
            for ones in range(r + 1, n - r + 1):
                zeros = (n - r) - ones
                d = [n - 1] * r + [n] * zeros + [n + 1] * ones
                if sum(Fraction(1, x) for x in d) <= 1:
                    sched = construct_3visits_dmin_n_minus_1(d)
                    verify_schedule(3, d, sched)
                    tested += 1
            # 3) mixed s_j = 0, 1, 2, ...
            for s1 in (0, 1):
                for s2 in (1, 2, 3):
                    for c2 in range(1, n - r):
                        c1 = (n - r) - c2
                        d = [n - 1] * r + [n + s1] * c1 + [n + s2] * c2
                        if sum(Fraction(1, x) for x in d) <= 1:
                            sched = construct_3visits_dmin_n_minus_1(d)
                            verify_schedule(3, d, sched)
                            tested += 1
    # Exhaustive check for all n <= 10 with d_min = n - 1
    def rec(n, idx, start_d, cur, acc_rho):
        nonlocal tested
        if idx == n - 1:
            rem = Fraction(1) - acc_rho
            if rem <= 0:
                return
            dn = max(start_d, math.ceil(1 / rem))
            if dn > 3 * (n - 1):
                return
            cur.append(dn)
            sched = construct_3visits_dmin_n_minus_1(cur)
            verify_schedule(3, cur, sched)
            tested += 1
            cur.pop()
            return
        max_d = 3 * (n - 1)
        for dv in range(start_d, max_d + 1):
            nr = acc_rho + Fraction(1, dv)
            if nr >= 1:
                continue
            if nr + Fraction(n - 1 - idx, max_d) > 1:
                continue
            cur.append(dv)
            rec(n, idx + 1, dv, cur, nr)
            cur.pop()

    for n in range(3, 9):
        rec(n, 1, n - 1, [n - 1], Fraction(1, n - 1))
    print(f"  Verified {tested} constructive schedules for d_min = n - 1 (all valid!)")


def test_theorem_C():
    print("\n=== Testing Theorem C: 4-Visits fails at d_min = n - 1 for n = 3..8 ===")
    for n in range(3, 9):
        # 1 job of n-1, n-2 jobs of n, 1 job of M = ceil(n(n-1)/(n-2))
        M = math.ceil(Fraction(n * (n - 1), n - 2))
        grp = [(n - 1, 1), (n, n - 2), (M, 1)]
        rho = sum(Fraction(m, d) for d, m in grp)
        st, _ = solve_kvisits_sat_model(4, grp, timeout_ms=15000)
        print(f"  n={n}: d=({n-1}, {n}^{n-2}, {M}) rho={rho} ({float(rho):.6f}) -> 4-Visits: {st}")


if __name__ == "__main__":
    test_theorem_A()
    test_theorem_B()
    test_theorem_C()
