#!/usr/bin/env python3
"""Extract concrete 3-Visits schedules via fast Z3 SAT encoding, and check structural properties."""

import re
import subprocess
from fractions import Fraction


def solve_kvisits_sat_model(k: int, groups: list[tuple[int, int]], timeout_ms: int = 30000):
    deadlines = []
    for d, m in groups:
        deadlines.extend([d] * m)
    n = len(deadlines)
    L = k * n
    lines = []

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
            vnames = " ".join(v for _, v in vlist)
            lines.append(f"(assert (or {vnames}))")
            lines.append(f"(assert ((_ at-most 1) {vnames}))")

    for t in range(1, L + 1):
        vnames = " ".join(vars_at_day[t])
        lines.append(f"(assert (or {vnames}))")
        lines.append(f"(assert ((_ at-most 1) {vnames}))")

    for i, d in enumerate(deadlines):
        for r in range(1, k):
            next_map = dict(vars_of_jr[(i, r + 1)])
            for t, v in vars_of_jr[(i, r)]:
                allowed = [next_map[t2] for t2 in range(t + 1, t + d + 1) if t2 in next_map]
                if not allowed:
                    lines.append(f"(assert (not {v}))")
                else:
                    lines.append(f"(assert (=> {v} (or {' '.join(allowed)})))")

    for i in range(n - 1):
        if deadlines[i] == deadlines[i + 1]:
            for t1, v1 in vars_of_jr[(i, 1)]:
                for t2, v2 in vars_of_jr[(i + 1, 1)]:
                    if t2 <= t1:
                        lines.append(f"(assert (not (and {v1} {v2})))")

    lines.append("(check-sat)")
    lines.append("(get-model)")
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
    if status != "sat":
        return status, None

    # Parse (define-fun x_i_r_t () Bool true)
    sched = [-1] * L
    vis = [[] for _ in range(n)]
    for m_obj in re.finditer(r"define-fun x_(\d+)_(\d+)_(\d+) \(\) Bool\s+true", res.stdout):
        i, r, t = int(m_obj.group(1)), int(m_obj.group(2)), int(m_obj.group(3))
        vis[i].append(t)
        sched[t - 1] = i
    for i, d in enumerate(deadlines):
        vis[i].sort()
        assert len(vis[i]) == k
        assert vis[i][0] <= d
        for r in range(k - 1):
            assert 1 <= vis[i][r + 1] - vis[i][r] <= d
    assert -1 not in sched
    return "sat", (sched, vis, deadlines)


if __name__ == "__main__":
    for grp in [
        [(9, 2), (10, 7), (13, 1)],
        [(11, 3), (12, 7), (16, 1)],
        [(12, 4), (13, 4), (28, 10)],
        [(13, 3), (14, 7), (30, 8)],
    ]:
        rho = sum(Fraction(m, d) for d, m in grp)
        st, data = solve_kvisits_sat_model(3, grp, timeout_ms=45000)
        print(f"k=3 {grp} rho={rho} ({float(rho):.6f}) -> {st}", flush=True)
        if data and sum(m for _, m in grp) <= 12:
            sched, vis, deadlines = data
            for i, (d, v) in enumerate(zip(deadlines, vis)):
                print(f"  job {i:2d} (d={d:2d}): {v}  gaps={[v[0], v[1]-v[0], v[2]-v[1]]}")
