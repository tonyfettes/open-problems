#!/usr/bin/env python3
"""
Structural tests for 3-Visits:
1. Smallest rho <= 1 instance where round-robin fails (but 3-Visits succeeds).
2. Inspect 3-Visits schedule for (15,18,20; 5,3,10) where RR fails.
3. Canonical reserve-day property test for 3-Visits (does every schedulable instance have a
   schedule where job i visits p_i = min(d_i, p_{i+1}-1)?).
4. Exact proof check for 4-Visits failing on (n-1, n^{n-2}, ceil(n(n-1)/(n-2))) and lowest rho for k=4.
"""

import re
import subprocess
from fractions import Fraction
from inspect_3visits import solve_kvisits_sat_model


def solve_rr_z3(k: int, groups: list[tuple[int, int]], timeout_s: int = 10) -> str:
    n = sum(m for _, m in groups)
    L = k * n
    q = len(groups)
    lines = ["(set-logic QF_LIA)"]
    for g in range(q):
        lines.append(f"(declare-const F_{g}_0 Int)")
        lines.append(f"(assert (= F_{g}_0 0))")
        for t in range(1, L + 1):
            lines.append(f"(declare-const F_{g}_{t} Int)")
            lines.append(f"(assert (or (= F_{g}_{t} F_{g}_{t-1}) (= F_{g}_{t} (+ F_{g}_{t-1} 1))))")
        lines.append(f"(assert (= F_{g}_{L} {k * groups[g][1]}))")
    for t in range(1, L + 1):
        s = " ".join(f"F_{g}_{t}" for g in range(q))
        lines.append(f"(assert (= (+ {s}) {t}))")
    for g, (d, m) in enumerate(groups):
        if d <= L:
            lines.append(f"(assert (>= F_{g}_{d} {m}))")
        for t in range(1, L - d + 1):
            lines.append(f"(assert (=> (<= F_{g}_{t} {(k-1)*m}) (>= (- F_{g}_{t+d} F_{g}_{t}) {m})))")
    lines.append("(check-sat)")
    smt = "\n".join(lines) + "\n"
    res = subprocess.run(["z3", "-in", f"-T:{timeout_s}"], input=smt, text=True, capture_output=True)
    return res.stdout.strip().splitlines()[0] if res.stdout.strip() else "unknown"


def check_reserve_day_3visits(deadlines: list[int]) -> tuple[str, str]:
    """
    Check if 3-Visits instance is schedulable, AND whether it has a schedule
    where each job i visits its canonical reserve day p_i (backward from 3n+1 or from d_n).
    Also check standard 2-Visits reserve-day definition p_i = min(d_i, p_{i+1}-1) starting from p_{n+1}=3n+1.
    """
    d = sorted(deadlines)
    n = len(d)
    L = 3 * n
    p = [0] * n
    nxt = L + 1
    for i in range(n - 1, -1, -1):
        p[i] = min(d[i], nxt - 1)
        nxt = p[i]

    # Encode full 3-Visits + extra constraint: job i visits day p[i] (as one of its 3 visits)
    lines = []
    vars_at_day = [[] for _ in range(L + 1)]
    vars_of_jr = {}
    for i, di in enumerate(d):
        for r in range(1, 4):
            lo, hi = r, min(L - (3 - r), r * di)
            vlist = []
            for t in range(lo, hi + 1):
                v = f"x_{i}_{r}_{t}"
                lines.append(f"(declare-const {v} Bool)")
                vars_at_day[t].append(v)
                vlist.append((t, v))
            vars_of_jr[(i, r)] = vlist
            vnames = " ".join(v for _, v in vlist)
            lines.append(f"(assert (or {vnames}))")
            lines.append(f"(assert ((_ at-most 1) {vnames}))")

    for t in range(1, L + 1):
        vnames = " ".join(vars_at_day[t])
        lines.append(f"(assert (or {vnames}))")
        lines.append(f"(assert ((_ at-most 1) {vnames}))")

    for i, di in enumerate(d):
        for r in range(1, 3):
            nmap = dict(vars_of_jr[(i, r + 1)])
            for t, v in vars_of_jr[(i, r)]:
                allowed = [nmap[t2] for t2 in range(t + 1, t + di + 1) if t2 in nmap]
                if not allowed:
                    lines.append(f"(assert (not {v}))")
                else:
                    lines.append(f"(assert (=> {v} (or {' '.join(allowed)})))")

    base_smt = "\n".join(lines) + "\n"
    res1 = subprocess.run(["z3", "-in", "-T:10"], input=base_smt + "(check-sat)\n", text=True, capture_output=True)
    st_full = res1.stdout.strip().splitlines()[0] if res1.stdout.strip() else "unknown"
    if st_full != "sat":
        return st_full, "n/a"

    # Now require each job i to visit p[i] on some visit r in {1,2,3}
    extra = []
    for i in range(n):
        pi = p[i]
        opts = [v for r in range(1, 4) for t, v in vars_of_jr[(i, r)] if t == pi]
        if not opts:
            return st_full, "unsat"
        extra.append(f"(assert (or {' '.join(opts)}))")
    res2 = subprocess.run(
        ["z3", "-in", "-T:10"],
        input=base_smt + "\n".join(extra) + "\n(check-sat)\n",
        text=True,
        capture_output=True,
    )
    st_res = res2.stdout.strip().splitlines()[0] if res2.stdout.strip() else "unknown"
    return st_full, st_res


def main():
    print("=== 1. Check Round-Robin failure on small rho<=1 3-Visits instances ===")
    candidates = [
        [(2, 1), (3, 1), (6, 1)],
        [(3, 1), (4, 2), (6, 1)],
        [(4, 1), (5, 3), (7, 1)],
        [(4, 2), (5, 1), (6, 1), (8, 1)],
        [(5, 1), (7, 2), (8, 4)],
        [(10, 2), (11, 2), (13, 8)],
        [(15, 5), (18, 3), (20, 10)],
    ]
    for grp in candidates:
        rho = sum(Fraction(m, d) for d, m in grp)
        rr = solve_rr_z3(3, grp, timeout_s=10)
        print(f"  {grp} rho={rho} ({float(rho):.6f}) -> RR={rr}")

    print("\n=== 2. Check Reserve-Day Lemma failure for 3-Visits (distinct & small sets) ===")
    # Test small distinct sets with n=3,4,5 (both rho<=1 and rho>1)
    found_distinct = 0
    found_rho1 = 0
    for d in [
        [2, 3, 5],
        [2, 3, 6],
        [2, 4, 5, 6],
        [3, 4, 5, 6],
        [2, 4, 6, 7],
        [3, 4, 4, 6],
        [4, 5, 5, 5, 7],
        [2, 3, 7, 8],
        [2, 4, 5, 7],
        [2, 4, 5, 8],
        [2, 4, 5, 20],
        [3, 4, 5, 6, 7],
        [2, 5, 6, 7, 8],
        [3, 4, 5, 5],
    ]:
        sf, sr = check_reserve_day_3visits(d)
        if sf == "sat" and sr == "unsat":
            rho = sum(Fraction(1, x) for x in d)
            print(f"  RESERVE-DAY FAILS: d={d} rho={rho} ({float(rho):.6f}) full={sf} reserve={sr}")
            if len(set(d)) == len(d):
                found_distinct += 1
            if rho <= 1:
                found_rho1 += 1

    # Exhaustively search small n=3,4,5 for smallest reserve-day failure (any rho, and rho<=1)
    print("\n=== 3. Exhaustive small n=3,4 reserve-day check for 3-Visits ===")
    for n in (3, 4):
        max_d = 3 * (n - 1)
        fails = []
        def rec(idx, start, cur):
            if idx == n:
                sf, sr = check_reserve_day_3visits(cur)
                if sf == "sat" and sr == "unsat":
                    fails.append(list(cur))
                return
            for dv in range(start, max_d + 1):
                cur.append(dv)
                rec(idx + 1, dv, cur)
                cur.pop()
        if n == 3:
            rec(0, 2, [])
        else:
            # For n=4 check rho in [0.9, 1.3] with d <= 10
            for a in range(2, 8):
                for b in range(a, 9):
                    for c in range(b, 10):
                        for dd in range(c, 11):
                            cur = [a, b, c, dd]
                            rho = sum(Fraction(1, x) for x in cur)
                            if Fraction(9, 10) <= rho <= Fraction(13, 10):
                                sf, sr = check_reserve_day_3visits(cur)
                                if sf == "sat" and sr == "unsat":
                                    fails.append(cur)
                                    if len(fails) >= 5:
                                        break
                        if len(fails) >= 5: break
                    if len(fails) >= 5: break
                if len(fails) >= 5: break
        print(f"  n={n}: reserve-day failures found = {len(fails)}, examples = {fails[:5]}")


if __name__ == "__main__":
    main()
