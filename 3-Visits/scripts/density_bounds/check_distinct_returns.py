#!/usr/bin/env python3
"""Reservations for distinct deadlines and the excess-count corollary.

The proof uses log(71/25). The checks compare densities with rational
upper and lower bounds for this logarithm. Input deadlines are sorted.
"""

import argparse
import math
import random
import sys
from fractions import Fraction as F
from heapq import merge
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "calendars"))
from verify_theorems import verify_schedule


def logarithm(terms):
    t = F(23, 48)
    lo = 2*sum(t**j/j for j in range(1, 2*terms, 2))
    return lo, lo + 2*t**(2*terms+1)/((2*terms+1)*(1-t*t))


def check_constants():
    K, h = F(71, 25), F(13, 24)
    delta, gamma = 8/K-2, h*(1+2/K)
    c = 3+delta
    assert (delta, gamma, c) == (F(58, 71), F(1573, 1704), F(271, 71))
    assert sum(F(1, 2)**j/math.factorial(j) for j in range(6)) > F(61, 37)
    assert sum(F(21, 20)**j/math.factorial(j) for j in range(5)) > K
    assert h*(1-h) < 3*(2*h-1)
    a = 4*c*(2*c+1)/K
    b, e = 2*(c+1), (2*c+1)*h-c*(1-h)+gamma
    assert (b, e) == (F(684, 71), F(2187, 568))
    quad, lin, const = 2*a-b*b, 3*h*a-2*b*e, h*h*a-e*e
    assert (quad, lin, const) == (F(6824, 357911), F(885241, 715822),
                                  -F(248838491, 206156736))
    assert min(quad, lin, quad+lin+const) > 0
    e_upper = sum(F(1, math.factorial(k)) for k in range(7)) + F(8, 7*math.factorial(7))
    assert e_upper < F(68, 25)
    assert 1+F(2, 29)*(1-F(25, 68)) < logarithm(5)[0]


def distinct_dates(ds):
    """Compute the two lists Q and S with the original ds dates reserved."""
    occupied = set(ds)
    assert len(occupied) == len(ds) and ds[0] >= 2
    Q = [0]*len(ds)
    t = 2*ds[-1]+1
    for i in range(len(ds)-1, -1, -1):
        t = min(t-1, 2*ds[i])
        while t in occupied:
            t -= 1
        assert t >= 1
        Q[i] = t
        occupied.add(t)
    S = []
    t = 0
    for d, q in zip(ds, Q):
        t += 1
        while t in occupied:
            t += 1
        assert t <= d+max(d, q), (ds, Q, S, t)
        S.append(t)
    return Q, S


def distinct(ds):
    if not ds:
        return []
    if ds[0] == 1:
        return [0]*3 + [job+1 for job in distinct([d-3 for d in ds[1:]])]
    Q, S = distinct_dates(ds)
    lists = (zip(dates, range(len(ds))) for dates in (ds, Q, S))
    return [i for _, i in merge(*lists)]


def tighten(ds):
    p = list(ds)
    for i in range(len(ds)-2, -1, -1):
        p[i] = min(ds[i], p[i+1]-1)
    return p


def density(ds):
    return sum(F(1, d) for d in ds)


def all_distinct(D):
    scale = math.lcm(*range(1, D+1))
    weights = [0]+[scale//d for d in range(1, D+1)]
    lo, hi = logarithm(40)
    budget = int(scale*lo)
    assert budget == int(scale*hi), "increase the number of terms"
    ds = []
    total = above = old_fail = 0

    def visit(d, cost):
        nonlocal total, above, old_fail
        for value in range(d, D+1):
            amount = cost+weights[value]
            if amount > budget:
                continue
            ds.append(value)
            word = distinct(ds)
            verify_schedule(3, ds, word)
            total += 1
            above += amount > scale
            j = 0
            for i, a in enumerate(ds, 1):
                while j < len(ds) and ds[j] <= 2*a:
                    j += 1
                if 2*i+j > 2*a:
                    old_fail += 1
                    break
            visit(value+1, amount)
            ds.pop()

    visit(1, 0)
    print("maximum", D, "distinct", total, "above one", above,
          "earlier count failed", old_fail, flush=True)


def repeated(trials, seed):
    rng = random.Random(seed)
    checked = 0
    lo = logarithm(10)[0]
    while checked < trials:
        # Generate an increasing sequence, delay some of its dates until
        # they coincide, then remove any suffix in excess of density one.
        a = rng.randint(16, 300)
        excess = rng.randint(1, a//16)
        ds = [a]*(excess+1)
        for p in range(a+1, 4*a+1):
            if rng.randrange(5):
                ds.append(max(ds[-1], p+rng.randrange(excess+1)))
        scale = math.lcm(*ds)
        cost = 0
        for i, d in enumerate(ds):
            cost += scale//d
            if cost > scale:
                ds = ds[:i]
                break
        p = tighten(ds)
        assert max(d-q for d, q in zip(ds, p)) <= excess and density(ds) <= 1
        assert density(p) < lo
        word = distinct(p)
        verify_schedule(3, p, word)
        verify_schedule(3, ds, word)
        checked += 1
    print("seed", seed, "repeated", checked, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-D", type=int, default=16)
    parser.add_argument("--trials", type=int, default=50)
    parser.add_argument("--seed", type=int, default=382)
    args = parser.parse_args()
    assert __debug__, "use Python with assertions enabled"
    check_constants()
    assert distinct_dates([3, 4, 5, 9, 10]) == ([6, 7, 8, 18, 20], [1, 2, 11, 12, 13])
    verify_schedule(3, [2, 4, 4], ["ABC".index(c) for c in "ABACABCBC"])
    all_distinct(args.max_D)
    repeated(args.trials, args.seed)


if __name__ == "__main__":
    main()
