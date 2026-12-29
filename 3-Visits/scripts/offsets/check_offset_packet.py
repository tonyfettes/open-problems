#!/usr/bin/env python3
"""Check staggered reservations with an initial offset. Run with assertions."""

import argparse
import math
import random
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "counterexamples"))
from check_prefix_retirement import density, independent


def packet(c, k, p, j):
    """The first k tasks and j additional tasks. Dates start at c+1."""
    D = c+k
    B = p-k-j
    assert 0 < k < p <= D and 0 <= j < p-k
    jobs = {}

    def put(t, label):
        assert t > c and t not in jobs
        jobs[t] = label

    for i in range(1, k+1):
        for r in range(3):
            put(c+i+r*p, i-1)
    for i in range(1, j+1):
        put(D+i, k+i-1)
        for r in (1, 2):
            put(D+r*p+i+min(i, B), k+i-1)
    return jobs


def verify(ds, c, word):
    visits = [[0] for _ in ds]
    for t, i in enumerate(word, c+1):
        assert 0 <= i < len(ds)
        visits[i].append(t)
    for d, dates in zip(ds, visits):
        assert len(dates) == 4 and all(y-x <= d for x, y in zip(dates, dates[1:]))


def windows(limit):
    cases = Counter()
    for D in range(2, limit+1):
        for p in range(2, D+1):
            for k in range(1, p):
                c, H = D-k, p-k
                for j in range(H):
                    B = H-j
                    jobs = packet(c, k, p, j)
                    end = D+2*p+H
                    free = [t for t in range(c+1, end+B+1) if t not in jobs]
                    assert len(free) == 4*B
                    assert all(free[i+B]-t <= p for i, t in enumerate(free[:3*B]))
                    count = 0
                    for t in range(c+1, end+1):
                        count += t not in jobs
                        if t >= D+H:
                            assert count >= math.ceil(F(B*t, D+p))
                    cases["packets"] += 1
                    cases["p < D"] += p < D
                    cases["j > B"] += j > B
    print("calendar tests", dict(cases), flush=True)


def lift(ds, c, k, p, counts):
    D, H = c+k, p-k
    assert all(d >= c+i for i, d in enumerate(ds, 1))
    assert p <= min(D, ds[0]) and H > 0
    assert density(ds[k:]) <= F(H, D+p)
    j = sum(d < D+H for d in ds[k:])
    B = H-j
    jobs = packet(c, k, p, j)
    tail = [math.ceil(F(B*d, D+p)) for d in ds[k+j:]]
    assert density(tail) <= 1
    remaining = independent(tail) if tail else []
    t = c
    for i in remaining:
        t += 1
        while t in jobs:
            t += 1
        jobs[t] = k+j+i
    verify(ds, c, [jobs[t] for t in sorted(jobs)])
    counts["schedules"] += 1
    counts["with tail"] += bool(tail)
    counts["with early jobs"] += j > 0
    counts["virtual equality"] += density(tail) == 1
    counts["p < D"] += p < D


def small(limit):
    counts = Counter()
    for n in range(2, limit+1):
        for c in range(1, limit+1):
            for ds in combinations_with_replacement(range(c+1, 2*limit+1), n):
                if any(d < c+i for i, d in enumerate(ds, 1)):
                    continue
                a = ds[0]
                if density(ds)+F(c, 2*a) > 1:
                    continue
                for k in range(1, n):
                    D = c+k
                    if ds[k-1] != D:
                        continue
                    counts["tight"] += 1
                    q = ds[:k].count(a)
                    if (c+2*q)*D < 2*(k-q)*a:
                        continue
                    assert a > k
                    lift(ds, c, k, a, counts)
    print("tight prefixes", dict(counts), flush=True)


def seeded(trials):
    rng = random.Random(382)
    counts = Counter()
    for _ in range(trials):
        D = rng.randint(2, 100)
        p = rng.randint(2, D)
        k = rng.randint(1, p-1)
        c, H = D-k, p-k
        ds = [max(c+i, p) for i in range(1, k+1)]
        j = rng.randrange(H)
        early = list(range(D+1, D+j+1))
        left = F(H, D+p)-density(early)
        if left <= 0:
            early = []
            left = F(H, D+p)
        # Build an easy tail, sometimes exactly on the density boundary.
        r = rng.randint(1, 12)
        last = max(math.ceil(r/left), D+H, D+len(early)+r)
        tail = [last+rng.randint(0, i) for i in range(r)]
        lift(ds+early+sorted(tail), c, k, p, counts)
    print("seeded", dict(counts), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--days", type=int, default=25)
    parser.add_argument("--limit", type=int, default=7)
    parser.add_argument("--trials", type=int, default=2000)
    args = parser.parse_args()
    windows(args.days)
    small(args.limit)
    seeded(args.trials)
