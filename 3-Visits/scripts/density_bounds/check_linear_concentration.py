#!/usr/bin/env python3
"""Regression checks for quantitative/linear_concentration.md."""

import argparse
import math
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "few_classes"))
from check_two_classes import construct, decision
from check_scaled_bands import construct as scaled, density, interleave, verify_schedule

RATIOS = [F(1), F(3, 2), F(2), F(3)]


def relative(r):
    return min(abs(r-s)/max(r, s) for s in RATIOS)


def lemma(limit):
    counts = Counter()
    ratios = {F(i, j) for j in range(1, limit+1) for i in range(j+1, 4*j+1)}
    for r in sorted(ratios-set(RATIOS)):
        for J in [F(14), F(29, 2)]:
            x = math.ceil(10*J/relative(r))
            y = int(r*x)
            z = x+y/r-J+1
            for w in (z, z+F(1, 3), z+2*J):
                U, V = int(w), int(r*w)
                solution = decision(U, x, V, y)
                assert solution is not None
                counts[solution[0]] += 1
                if w == z:
                    word = construct(U, x, V, y)
                    verify_schedule(3, [U]*x+[V]*y, word)
                    counts["words"] += 1
    print("two classes", limit, dict(counts), flush=True)


def triple(t):
    return [t*(ord(label)-65)+i for label in "AAABCDBBCDCD" for i in range(t)]


def lift(ds, word, rest):
    a = min(ds+rest)
    rate = density(ds)-F(13, a)
    assert 0 < rate < 1 and density(ds+rest) <= 1
    b = [int(rate*d) for d in ds]
    verify_schedule(3, b, word)
    tail = [int((1-rate)*d) for d in rest]
    result = interleave(rate, word, scaled(tail, Counter()))
    verify_schedule(3, ds+rest, result)
    return len(result)//3


def regressions():
    assert 12+247+1232*705+481+F(28, 27)*44*705 < 910000
    assert F(28, 27)**3 < F(9, 8)
    for x in RATIOS:
        for y in RATIOS:
            if x > y:
                continue
            assert y/x in RATIOS or y/x == F(4, 3)
            for z in RATIOS:
                if x*z != y:
                    assert max(y/(x*z), x*z/y) >= F(9, 8)
    for t in (1, 2, 9, 151):
        verify_schedule(3, [2*t]*t+[4*t]*t+[6*t]*(2*t), triple(t))

    # Verify rounded representative deadlines and the actual combined
    # physical calendar. The suffix uses the analytic 1-12/a construction.
    a = 120000
    rest = [a]*5200+[a+3]*4000+[2*a]*1800
    x, y = 2000, 3500
    ds = [a]*x+[7*a//4]*y
    p = density(ds)-F(13, a)
    word = construct(int(p*a), x, int(p*(7*a//4)), y)
    pair_size = lift(ds, word, rest)
    t = 10000
    ds = [a]*t+[2*a*28//27]*t+[3*a*28//27]*(2*t)
    triple_size = lift(ds, triple(t), rest)
    print("lift sizes", pair_size, triple_size)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10)
    args = parser.parse_args()
    regressions()
    lemma(args.limit)
