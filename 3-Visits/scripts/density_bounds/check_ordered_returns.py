#!/usr/bin/env python3
"""Check the sharp threshold of ordered first reservations with repetitions."""

import argparse
import math
import sys
from bisect import bisect_right
from fractions import Fraction
from heapq import merge
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "calendars"))
from verify_theorems import clock_2deadlines, verify_schedule
from check_distinct_returns import tighten


def ordered(ds, check_ranks=False):
    """Return a compact word or None for failure of this rule only."""
    p = tighten(ds)
    n = len(ds)
    if n and p[0] < 1:
        return None
    taken = set(p)
    q = [0]*n
    t = 0
    lower = None
    for i in reversed(range(n)):
        bound = p[i]+ds[i]
        if check_ranks:
            margin = bound-bisect_right(p, bound)-(i+1)
            # At the threshold the rank estimate in Section 2 holds.
            assert margin > i+1 or 3*margin > ds[i], (ds, i, margin)
            lower = margin if lower is None else min(lower, margin)
        t = bound if i == n-1 else min(bound, t-1)
        while t in taken:
            t -= 1
        if t < 1:
            return None
        if check_ranks:
            assert t-bisect_right(p, t) == i+1+lower
        taken.add(t)
        q[i] = t
    rest = []
    t = 0
    for i, d in enumerate(ds):
        t += 1
        while t in taken:
            t += 1
        if t > d+max(p[i], q[i]):
            return None
        rest.append(t)
    return [i for _, i in merge(*(zip(row, range(n)) for row in (p, q, rest)))]


def sweep(D):
    # alpha = (2 sqrt(3) - 1)/3, hence this is floor(scale*alpha).
    scale = math.lcm(*range(1, D+1))
    budget = (math.isqrt(12*scale*scale)-scale)//3
    weights = [0]+[scale//x for x in range(1, D+1)]
    ds = []
    count = repeated = 0

    def visit(low, room, has_copy):
        nonlocal count, repeated
        for d in range(low, D+1):
            if weights[d] > room:
                continue
            dup = has_copy or bool(ds and ds[-1] == d)
            ds.append(d)
            word = ordered(ds, check_ranks=True)
            assert word is not None, ds
            verify_schedule(3, ds, word)
            count += 1
            repeated += dup
            visit(d, room-weights[d], dup)
            ds.pop()

    visit(1, budget, False)
    print("maximum", D, "inputs", count, "including repetitions", repeated, flush=True)


def family(limit):
    count = 0
    best = None
    for A in range(5, limit+1):
        # floor(A*(sqrt(3)-1)/3)
        x = (math.isqrt(3*A*A)-A)//3
        B = A+3*x-1
        density = Fraction(x, A)+Fraction(A, B)
        assert 3*x <= A and density <= 1 and (3*density+1)**2 > 12
        ds = [A]*x+[B]*A
        assert tighten(ds) == list(range(2*x, B+1))
        assert ordered(ds) is None
        verify_schedule(3, ds, clock_2deadlines(3, A, x, B, A))
        count += 1
        best = min(best or (density, A, x, B), (density, A, x, B))
    print("ordered failures with independent schedules", count, "least density", best)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-D", type=int, default=13)
    parser.add_argument("--family", type=int, default=200)
    args = parser.parse_args()
    sweep(args.max_D)
    family(args.family)
