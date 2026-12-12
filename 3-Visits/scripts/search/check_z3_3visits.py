#!/usr/bin/env python3
"""Exact Z3 solver for k-Visits (using prefix-count / day-assignment encoding)."""

import subprocess
import sys
import tempfile
from fractions import Fraction


def solve_kvisits_z3(k: int, groups: list[tuple[int, int]], timeout_ms: int = 30000):
    """
    groups: list of (deadline, multiplicity)
    Returns ('sat', schedule) or ('unsat', None) or ('unknown', None)
    Uses individual job visit times t_{i,1} < t_{i,2} < ... < t_{i,k} in [1, k*n]
    with distinctness and deadline bounds + symmetry breaking within groups.
    """
    n = sum(m for _, m in groups)
    L = k * n
    lines = ["(set-logic QF_LIA)"]
    # Variables: v_{i}_{r} = day of r-th visit of job i (1..k)
    # Better for Z3: day-indexed or visit-indexed?
    # Let's use visit-time variables + distinct + symmetry breaking t_{i,1} < t_{i+1,1} within group!
    # Wait: within the same group, jobs are symmetric, so sorting by first visit t_{i,1} < t_{i+1,1} is 100% lossless!
    all_vars = []
    job = 0
    for d, m in groups:
        for idx in range(m):
            for r in range(1, k + 1):
                v = f"t_{job}_{r}"
                all_vars.append(v)
                lines.append(f"(declare-const {v} Int)")
                lines.append(f"(assert (and (>= {v} 1) (<= {v} {L})))")
            lines.append(f"(assert (<= t_{job}_1 {d}))")
            for r in range(1, k):
                lines.append(f"(assert (< t_{job}_{r} t_{job}_{r+1}))")
                lines.append(f"(assert (<= (- t_{job}_{r+1} t_{job}_{r}) {d}))")
            if idx > 0:
                lines.append(f"(assert (< t_{job-1}_1 t_{job}_1))")
            job += 1

    lines.append(f"(assert (distinct {' '.join(all_vars)}))")
    lines.append("(check-sat)")
    lines.append(f"(get-value ({' '.join(all_vars)}))")
    smt = "\n".join(lines) + "\n"

    res = subprocess.run(
        ["z3", "-in", f"-T:{timeout_ms // 1000}"],
        input=smt,
        text=True,
        capture_output=True,
    )
    out = res.stdout.strip().splitlines()
    if not out:
        return "unknown", None
    status = out[0].strip()
    if status == "unsat":
        return "unsat", None
    if status != "sat":
        return status, None

    # Parse schedule
    import re
    vals = {}
    for m_obj in re.finditer(r"\(t_(\d+)_(\d+)\s+(\d+)\)", res.stdout):
        vals[(int(m_obj.group(1)), int(m_obj.group(2)))] = int(m_obj.group(3))
    sched = [-1] * L
    job = 0
    deadlines = []
    for d, m in groups:
        for _ in range(m):
            deadlines.append(d)
            times = [vals[(job, r)] for r in range(1, k + 1)]
            assert times[0] <= d
            for r in range(k - 1):
                assert 1 <= times[r + 1] - times[r] <= d
            for t in times:
                assert sched[t - 1] == -1
                sched[t - 1] = job
            job += 1
    assert -1 not in sched
    return "sat", sched


def solve_kvisits_sat_z3(k: int, groups: list[tuple[int, int]], timeout_ms: int = 30000):
    """
    Boolean / PB encoding for Z3 (often much faster than QF_LIA distinct for n=15..25!).
    Actually let's use QF_FD / bitvector or pure SAT with x_{i,r,t} = job i's r-th visit is on day t.
    """
    n = sum(m for _, m in groups)
    L = k * n
    lines = []
    # x_i_r_t : Bool, job i does its r-th visit on day t
    # Valid range for r-th visit of job i with deadline d:
    # t >= r (and actually >= r), t <= min(L - (k-r), r*d)
    deadlines = []
    for d, m in groups:
        deadlines.extend([d] * m)

    # Declare booleans only in valid range
    vars_at_day = [[] for _ in range(L + 1)]
    vars_of_jr = {}
    for i, d in enumerate(deadlines):
        for r in range(1, k + 1):
            lo = r
            hi = min(L - (k - r), r * d)
            vlist = []
            for t in range(lo, hi + 1):
                v = f"x_{i}_{r}_{t}"
                lines.append(f"(declare-const {v} Bool)")
                vars_at_day[t].append(v)
                vlist.append((t, v))
            vars_of_jr[(i, r)] = vlist
            # Exactly one day for (i, r)
            vnames = " ".join(v for _, v in vlist)
            lines.append(f"(assert (or {vnames}))")
            lines.append(f"(assert ((_ at-most 1) {vnames}))")

    # Each day has exactly one visit
    for t in range(1, L + 1):
        vnames = " ".join(vars_at_day[t])
        lines.append(f"(assert (or {vnames}))")
        lines.append(f"(assert ((_ at-most 1) {vnames}))")

    # Gap constraints: if (i, r) is at t, then (i, r+1) is in [t+1, min(L, t+d)]
    for i, d in enumerate(deadlines):
        for r in range(1, k):
            next_map = dict(vars_of_jr[(i, r + 1)])
            for t, v in vars_of_jr[(i, r)]:
                allowed = [next_map[t2] for t2 in range(t + 1, t + d + 1) if t2 in next_map]
                if not allowed:
                    lines.append(f"(assert (not {v}))")
                else:
                    lines.append(f"(assert (=> {v} (or {' '.join(allowed)})))")

    # Symmetry breaking within identical deadline group:
    # If job i and i+1 have same deadline, job i's first visit < job i+1's first visit
    for i in range(n - 1):
        if deadlines[i] == deadlines[i + 1]:
            m1 = dict(vars_of_jr[(i, 1)])
            m2 = dict(vars_of_jr[(i + 1, 1)])
            for t1, v1 in vars_of_jr[(i, 1)]:
                for t2, v2 in vars_of_jr[(i + 1, 1)]:
                    if t2 <= t1:
                        lines.append(f"(assert (not (and {v1} {v2})))")

    lines.append("(check-sat)")
    smt = "\n".join(lines) + "\n"

    res = subprocess.run(
        ["z3", "-in", f"-T:{timeout_ms // 1000}"],
        input=smt,
        text=True,
        capture_output=True,
    )
    out = res.stdout.strip().splitlines()
    if not out:
        return "unknown"
    return out[0].strip()


if __name__ == "__main__":
    tests = [
        (4, [(2, 1), (3, 1), (6, 1)]),
        (4, [(4, 1), (5, 3), (7, 1)]),
        (4, [(6, 1), (7, 3), (13, 5)]),
        (3, [(11, 5), (12, 3), (28, 8)]),
        (3, [(11, 6), (12, 2), (28, 8)]),
    ]
    for k, grp in tests:
        rho = sum(Fraction(m, d) for d, m in grp)
        st = solve_kvisits_sat_z3(k, grp, timeout_ms=30000)
        print(f"k={k} groups={grp} rho={rho} ({float(rho):.6f}) -> {st}", flush=True)
