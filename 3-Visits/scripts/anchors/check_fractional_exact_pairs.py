#!/usr/bin/env python3
"""Audit the half-integral patterns and the two types of positive-phase placement."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement

from check_fractional_pair_obstruction import valid


def check_patterns(n):
    h = n-10
    base = {
        7: [(1, 2, 9), (7, 14, 21)],
        10: [(2, 12, 19), (4, 14, 24), (5, 15, 25), (6, 16, 24), (7, 17, 27),
             (9, 19, 28)] + [(3, 13, 23), (8, 18, 26), (10, 20, 30)]*2,
        11: [(1, 12, 21), (4, 15, 25), (5, 16, 27), (6, 17, 28)] + [(11, 22, 29)]*2,
    }
    patterns = {d+h: [tuple(t+h*((t+7)//10) for t in row) for row in rows]
                for d, rows in base.items()}
    patterns[n] += [(p, n+p, 2*n+p) for p in range(3, h+3)]*2
    assert {d: len(rows) for d, rows in patterns.items()} == {n-3: 2, n: 2*n-8, n+1: 6}
    assert sum(Fraction(len(rows), 2*d) for d, rows in patterns.items()) == (
        1 + Fraction(12, n*(n-3)*(n+1)))
    days = Counter()
    for d, rows in patterns.items():
        for a, b, c in rows:
            valid(d, (a, b, c))
            assert b-a == d or (b <= d and c-b == d)
            days.update((a, b, c))
    assert days == Counter({v: 2 for v in range(1, 3*n+1)})


def placements(ds, counts):
    n = len(ds)
    primary = set()
    qs, ms = [], []

    def visit(i):
        if i == n:
            if n+1 in qs:
                r, = set(range(1, n+1))-set(qs)
                assert r in ms
                u = max(n+1, 2*r-1)
                assert all(t in primary for t in range(1, u+1))
                assert sum((d <= u)+(m <= u)+(m+d <= u) for d, m in zip(ds, ms)) > u
                counts["late first"] += 1
            else:
                assert primary == set(range(1, 2*n+1))
                assert all(q+d == m for d, q, m in zip(ds, qs, ms))
                ends = [m+d-2*n for d, m in zip(ds, ms)]
                assert sum(ends) == sum(qs)
                assert sum(t*t for t in ends)-sum(q*q for q in qs) == (
                    2*sum((d-n)**2 for d in ds)) > 0
                counts["permutations"] += 1
            return
        d = ds[i]
        lo = qs[-1]+1 if i and ds[i-1] == d else 1
        for q in range(lo, d+1):
            if q in primary:
                continue
            qs.append(q)
            primary.add(q)
            for m in range(d+1, d+q+1):
                if m in primary:
                    continue
                ms.append(m)
                primary.add(m)
                visit(i+1)
                primary.remove(m)
                ms.pop()
            primary.remove(q)
            qs.pop()

    visit(0)


def main():
    parser = ArgumentParser()
    parser.add_argument("--max-n", type=int, default=60)
    parser.add_argument("--size", type=int, default=5)
    args = parser.parse_args()
    for n in range(10, args.max_n+1):
        check_patterns(n)
    counts = Counter()
    for n in range(2, args.size+1):
        for ds in combinations_with_replacement(range(1, n+2), n):
            if sum(ds) <= n*n and ds[0] < n:
                placements(ds, counts)
                counts["profiles"] += 1
    print("patterns 10..%d, placements through %d" % (args.max_n, args.size), counts)


if __name__ == "__main__":
    main()
