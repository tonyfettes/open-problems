#!/usr/bin/env python3
"""Replay the half-integral continuation obstruction in fractional_prefix.md."""

import argparse
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "calendars"))
from verify_theorems import verify_schedule

SEED = [
    ((3, 7, 11), (4, 8, 12)),
    ((2, 6, 11), (2, 7, 12)),
    ((3, 8, 13), (4, 9, 13)),
    ((5, 10, 14), (5, 10, 14)),
    ((6, 15, 16), (9, 15, 16)),
]


def check(n):
    B = 2*n*(n-1)
    ds = [n-1]+[n]*(n-2)+[2*n]+[B]*(n-3)
    assert Fraction(1, n-1)+Fraction(n-2, n)+Fraction(1, 2*n)+Fraction(n-3, B) == 1
    assert sum(ds[:n-1]) == n*(n-1)-1
    c = list(range(1, n-1))
    word = [0, 0]+c+[0, n-1]+c+[n-1, n-1]+c
    word.extend(i for i in range(n, len(ds)) for _ in range(3))
    verify_schedule(3, ds, word)

    def day(t):
        return t+(t//5)*(n-5)

    def expand(triple):
        return tuple(map(day, triple))

    assigned = [tuple(map(expand, pair)) for pair in SEED[:4]]
    for t in range(5, n):
        assigned.append(((t, t+n, t+2*n),)*2)
    assigned.append(tuple(map(expand, SEED[4])))
    assigned.append(((1, 3*n+2, 3*n+3),)*2)
    for i in range(n-4):
        t = 3*n+4+3*i
        assigned.append(((t, t+1, t+2),)*2)

    load = [0]*(3*len(ds)+1)
    for i, (d, choices) in enumerate(zip(ds, assigned, strict=True)):
        assert len(choices) == 2
        for a, b, c in choices:
            assert 1 <= a < b < c <= 3*len(ds)
            assert max(a, b-a, c-b) <= d
            assert (a == 1) == (i == n)
            for t in (a, b, c):
                load[t] += 1
    assert set(load[1:]) == {2}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=500)
    args = parser.parse_args()
    for n in range(5, args.limit+1):
        check(n)
    print("checked", args.limit-4, "fractional and integral calendars")
