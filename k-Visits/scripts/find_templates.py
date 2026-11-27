#!/usr/bin/env python3
"""
Search for and rigorously verify explicit periodic Pinwheel templates for:
  1. {3, 4}    (d_min_rem = 5, target R = max_{d>=5} d/w(d) < 10/3 = 3.3333)
  2. {3, 5}    (d_min_rem = 5, target R = max_{d>=5} d/w(d) < 25/9 = 2.7778)
  3. {3, 7}    (d_min_rem = 6, target R = max_{d>=6} d/w(d) < 7/3  = 2.3333)
  4. {3, 7, 7} (d_min_rem = 6, target R = max_{d>=6} d/w(d) < 35/9 = 3.8889)
Uses Z3 to find a periodic schedule of period P with F free slots whose cyclic
free-slot minimum window counts w(d) satisfy d/w(d) <= R for all d >= d_min.
"""

import math
import subprocess
import re
from fractions import Fraction

from verify_k_visits_theta import max_ratio_over_all_d, w_single


def eval_template(P: int, free_mask: list[int], d_min: int):
    """Return the worst free-slot ratio, a witness and one period of window counts."""
    assert len(free_mask) == P and all(bit in (0, 1) for bit in free_mask)
    free = [t for t, bit in enumerate(free_mask, 1) if bit]
    ratio, witness = max_ratio_over_all_d(P, free, d_min)
    return ratio, witness, [w_single(P, free, d) for d in range(1, P + 1)]


def find_template_z3(core_deadlines: list[int], P: int, d_min: int, target_R: Fraction, timeout_s: int = 20):
    """Search periodic templates with d/w(d) <= target_R for all d >= d_min."""
    assert P > 0 and d_min >= 1 and target_R > 0
    m = len(core_deadlines)
    # Use Int variables s_t in [0, m] where s_t == m means FREE,
    # or Booleans x_{t, j} (t=0..P-1, j=0..m) where j=m is FREE!
    lines = ["(set-logic QF_LIA)"]
    for t in range(P):
        for j in range(m + 1):
            lines.append(f"(declare-const x_{t}_{j} Int)")
            lines.append(f"(assert (or (= x_{t}_{j} 0) (= x_{t}_{j} 1)))")
        s = " ".join(f"x_{t}_{j}" for j in range(m + 1))
        lines.append(f"(assert (= (+ {s}) 1))")

    # Symmetry breaking: slot 0 is job 0
    lines.append("(assert (= x_0_0 1))")

    # Core job gap constraints: every cyclic window of length d_j has >= 1 occurrence of job j
    for j, dj in enumerate(core_deadlines):
        for start in range(P):
            terms = " ".join(f"x_{(start + off) % P}_{j}" for off in range(dj))
            lines.append(f"(assert (>= (+ {terms}) 1))")

    # Free count F = sum_t x_{t, m}
    lines.append("(declare-const F Int)")
    f_terms = " ".join(f"x_{t}_{m}" for t in range(P))
    lines.append(f"(assert (= F (+ {f_terms})))")
    # Need P / F <= target_R  <=>  F >= ceil(P / target_R)
    min_F = math.ceil(P / target_R)
    lines.append(f"(assert (>= F {min_F}))")

    # Enforce the first admissible deadline of every residue class. For
    # d=qP+r, any length-d window contains qF free slots before its suffix.
    for d in range(d_min, d_min + P):
        q, r = divmod(d, P)
        if r == 0:
            continue  # F >= ceil(P / target_R) already covers full periods.
        need = math.ceil(d / target_R)
        for start in range(P):
            terms = " ".join(f"x_{(start + off) % P}_{m}" for off in range(r))
            lines.append(f"(assert (>= (+ (* {q} F) {terms}) {need}))")

    lines.append("(check-sat)")
    lines.append("(get-model)")
    smt = "\n".join(lines) + "\n"
    res = subprocess.run(["z3", "-in", f"-T:{timeout_s}"], input=smt, text=True, capture_output=True)
    out = res.stdout.strip().splitlines()
    if not out or out[0].strip() != "sat":
        return None
    # Parse assignments
    vals = {}
    for m_obj in re.finditer(r"define-fun x_(\d+)_(\d+) \(\) Int\s+(\d+)", res.stdout):
        vals[(int(m_obj.group(1)), int(m_obj.group(2)))] = int(m_obj.group(3))
    sched = []
    free_mask = []
    for t in range(P):
        chosen = [j for j in range(m + 1) if vals.get((t, j), 0) == 1]
        assert len(chosen) == 1
        sched.append(chosen[0])
        free_mask.append(1 if chosen[0] == m else 0)
    # Verify core gaps
    for j, dj in enumerate(core_deadlines):
        for start in range(P):
            assert any(sched[(start + off) % P] == j for off in range(dj))
    R, worst_d, _ = eval_template(P, free_mask, d_min)
    assert R <= target_R
    return sched, free_mask, R, worst_d


def search_case(name, core, d_min, limit_R, target_R, periods):
    print(f"\n=== Searching template for {name}: core={core}, d_min={d_min}, strict limit < {limit_R} ({float(limit_R):.5f}), target <= {target_R} ({float(target_R):.5f}) ===", flush=True)
    for P in periods:
        ans = find_template_z3(core, P, d_min, target_R, timeout_s=15)
        if ans is not None:
            sched, free_mask, R, worst_d = ans
            F = sum(free_mask)
            sym = "".join("*" if s == len(core) else chr(ord("A") + s) for s in sched)
            slack = limit_R - R
            print(f"  FOUND P={P}, F={F} (free={F/P:.4f}): R={R} ({float(R):.6f}) at d={worst_d}, slack={slack} ({float(slack):.6f})")
            print(f"    pattern: {sym}", flush=True)
            return P, sched, R
        else:
            print(f"  P={P}: no template found", flush=True)
    return None


if __name__ == "__main__":
    # 1. {3, 4}: rem density <= 1/4 + eps, need R < (5/6)/(1/4) = 10/3 = 3.3333
    search_case("{3, 4}", [3, 4], 5, Fraction(10, 3), Fraction(16, 5), [11, 16, 17, 19, 23, 25, 28, 35])
    # 2. {3, 5}: rem density <= 3/10 + eps, need R < (5/6)/(3/10) = 25/9 = 2.7778
    search_case("{3, 5}", [3, 5], 5, Fraction(25, 9), Fraction(8, 3), [13, 14, 15, 17, 19, 20, 22, 23])
    # 3. {3, 7}: rem density <= 15/42 = 5/14 + eps, need R < (5/6)/(5/14) = 7/3 = 2.3333
    search_case("{3, 7}", [3, 7], 6, Fraction(7, 3), Fraction(9, 4), [13, 15, 17, 19, 20, 21, 23, 25])
    # 4. {3, 7, 7}: rem density <= 3/14 + eps, need R < (5/6)/(3/14) = 35/9 = 3.8889
    search_case("{3, 7, 7}", [3, 7, 7], 6, Fraction(35, 9), Fraction(7, 2), [13, 14, 15, 16, 18, 19, 20, 21])
