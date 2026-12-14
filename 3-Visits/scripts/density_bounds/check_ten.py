#!/usr/bin/env python3
"""Exact checks of the prefix choice and the 1-10/a construction in ten.md."""

import argparse
import math
import random
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "fixed_count"))
from check_extra_opening import beta, density, extra, interleave, normalized_word, verify_schedule


def part(ds, stats, audit):
    """Return the scaled first band and its slot rate, even for a partial test."""
    a = ds[0]
    x = [F(a, d) for d in ds]
    S = F(0)
    for m, u in enumerate(x):
        if 11*u < 9:
            break
        if S+u > (m+1+F(3, 4))*u and (6-1/u)*(S+u) < 4*(m+1)+F(21, 10):
            break
        S += u
    else:
        m, u = len(ds), F(0)
    v = x[m-1]
    assert m >= 1 and 11*v >= 9
    assert S <= (m+F(3, 4))*v or (6-1/v)*S >= 4*m+F(21, 10)
    if 11*u <= 9:
        z = F(1)
        b = [math.ceil(S/y) for y in x[:m]]
        stats["ceil"] += 1
    else:
        z = 10-11*u
        b = [int((S+z)/y) for y in x[:m]]
        stats["floor"] += 1
        stats["below ceil"] += any(k*y < S for k, y in zip(b, x))
        if audit:
            L, delta = S-m*u, F(5, 6)-u
            assert m >= 4 and 3*u/4 < L < F(9, 2)*(m+1)*delta
            w = [y/(S+z-y) for y in x[:m]]
            assert w[0] < 2*w[-1] and density(b) < sum(w) < 1
    assert density(b) <= 1 and z+11*u <= 10
    U, V = m-b[0], b[-1]-m
    if min(U, V) >= 2:
        assert m >= 6*U+V+1 and 2*m >= 9*V+2*U+4
        stats["new row range"] += m < 5*V+U
    assert all(k*y <= S+z for k, y in zip(b, x))
    return b, (S+z)/a


def construct(ds, stats, audit=False):
    stack = []
    while True:
        a = ds[0]
        assert density(ds)+F(10, a) <= 1
        b, rate = part(ds, stats, audit)
        m = len(b)
        word = normalized_word(b, stats)
        if m == len(ds):
            break
        D = ds[m]
        B = 1-rate-F(1, D)
        assert 0 < density(ds[m:]) <= B-F(10, D)
        stack.append((rate, word))
        ds = [int((1-rate)*d) for d in ds[m:]]
    for rate, prefix in reversed(stack):
        word = interleave(rate, prefix, word)
    return word


def small(limit):
    """All sorted inputs with maximum at most limit under the charged bound."""
    stats = Counter()
    total = edge = 0
    for a in range(11, limit+1):
        for n in range(1, int(F(a-10, a)*limit)+1):
            for rest in combinations_with_replacement(range(a, limit+1), n-1):
                ds = (a,)+rest
                cost = density(ds)+F(10, a)
                if cost <= 1:
                    verify_schedule(3, ds, construct(ds, stats, True))
                    total += 1
                    edge += cost == 1
    print("all through deadline", limit, "inputs", total, "equality", edge, dict(stats),
          flush=True)


def boundary(trials):
    """Try the additional row range separately from the density induction."""
    rng = random.Random(110010)
    stats = Counter()
    for _ in range(trials):
        V = rng.randint(6, 120)
        U = rng.randint(2, (4*V-2)//5)
        n = rng.randint(max(6*U+V+1, (9*V+1)//2+U+2), 5*V+U-1)
        high = rng.randint(1, V)
        ds = [n-U]+[n+high]*(n-2)+[n+V]
        room = beta(n)-density(ds)
        assert room >= 0
        for j in range(1, n-1):
            lower = max(n-U, math.ceil(1/(F(1, n+high)+room)))
            d = rng.choice([lower, rng.randint(lower, n+high), n+high])
            ds[j] = d
            room -= F(1, d)-F(1, n+high)
        ds.sort()
        assert density(ds) <= beta(n) and n < 5*V+U
        verify_schedule(3, ds, extra(ds, stats, audit=True))
    print("additional row inputs", trials, dict(stats), flush=True)


def scaled(trials):
    rng = random.Random(76101)
    stats = Counter()
    edge = 0
    for _ in range(trials):
        a = rng.randint(15, 360)
        # Concentrate mass just beyond 6/5 and near 11/9.
        ds = [a]*rng.choice([1, 2, 4, rng.randint(1, a-11)])
        room = F(a-10-len(ds), a)
        for _ in range(7):
            d = rng.choice([6*a//5+1, 11*a//9, 11*a//9+1, rng.randint(a, 4*a)])
            ds.extend([d]*rng.randint(0, int(room*d)))
            room = 1-F(10, a)-density(ds)
        ds.extend([a]*int(room*a))
        ds.sort()
        verify_schedule(3, ds, construct(ds, stats, True))
        edge += density(ds)+F(10, a) == 1
    print("seeded schedules", trials, "equality", edge, dict(stats), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=22)
    parser.add_argument("--trials", type=int, default=1000)
    args = parser.parse_args()
    small(args.limit)
    boundary(args.trials)
    scaled(args.trials)
