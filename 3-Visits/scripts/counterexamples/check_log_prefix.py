#!/usr/bin/env python3
"""Exact regressions for the last-violating-prefix bounds in log_prefix.md."""

import argparse
import math
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, combinations_with_replacement

LOW = F("0.1785606278")
HIGH = F("0.1785606279")


@cache
def log_interval(z):
    """Bound log(z) by reducing the argument and using positive terms."""
    z = F(z)
    assert z >= 1
    if z > 2:
        a, b = log_interval(2)
        c, d = log_interval(z/2)
        return a+c, b+d
    w = (z-1)/(z+1)
    v = w*w
    power, total = w, F(0)
    for j in range(64):
        total += 2*power/(2*j+1)
        power *= v
    return total, total+2*power/(129*(1-v))


def constants():
    assert log_interval(3/LOW)[0] > 3-LOW
    assert log_interval(3/HIGH)[1] < 3-HIGH
    assert 11/LOW < F("61.604") and 1/LOW < F("5.601")
    assert log_interval(F("20.086"))[0] > 3
    r, L = F("4.89"), F("1.587")
    assert log_interval(r)[0] > L
    assert r > F("3.002")
    assert 5*(3-HIGH-L)-1+HIGH*r-2/r < F("1.998")*(3-HIGH)
    print("rational bounds on lambda, exp(3) and the three-date integral passed")


@cache
def logarithmic(n, i, s):
    """Enclose G_(n+s)(i+s) by monotonicity of the integrand in lambda."""
    def endpoint(lam, j):
        b = 3-lam
        return log_interval(1+b*(i+s)/(lam*(n+s)))[j]/b
    return endpoint(HIGH, 0), endpoint(LOW, 1)


@cache
def restricted(a, n, i):
    x, y = log_interval(1+F(3*i, a))
    u, v = log_interval(1+F(3*n, a))
    return x/v, y/u


def split(ds, mode, total):
    """Check the last violation against all exact shortened-suffix costs."""
    a, n = ds[0], len(ds)
    s = 10 if mode == "exact" else 0
    if mode == "lower" and log_interval(1+F(3*n, a))[0] < 3:
        return
    for i in range(n-1, 0, -1):
        lo, hi = (restricted(a, n, i) if mode == "lower"
                  else logarithmic(n, i, s))
        if total[i-1] <= lo:
            continue
        if total[i-1] <= hi:
            return "undecided"
        assert ds[i] > 3*i
        if mode == "lower":
            assert ds[i]-3*i >= a
        shortened = sum(F(1, x-3*i) for x in ds[i:])
        assert shortened+F(s, ds[i]-3*i) <= 1, (ds, mode, i)
        return i
    return None


def run(limit):
    cases = Counter()

    def test(ds):
        a, n = ds[0], len(ds)
        prefix = list(accumulate(F(1, x) for x in ds))
        if prefix[-1] > 1:
            return
        cases["inputs"] += 1
        for mode in ("global", "exact", "lower"):
            i = split(ds, mode, prefix)
            assert i != "undecided", (ds, mode)
            if i:
                cases[mode] += 1
            if mode == "lower" and log_interval(1+F(3*n, a))[0] >= 3:
                assert i
            if mode == "global" and 100*n >= 489*a and not i:
                virtual = [x-min(3, (x+a-1)//a) for x in ds[1:]]
                assert sum(F(1, x) for x in virtual) <= 1
                cases["three dates"] += 1
            if mode == "exact" and 1000*(n+10) >= 61604*a:
                assert i

    # Enumerate every legal-density multiset with deadlines <= limit.
    for n in range(2, limit+1):
        for ds in combinations_with_replacement(range(2, limit+1), n):
            # Skip large families before using rational prefixes.
            if n*ds[0]+ds[-1]-ds[0] > ds[0]*ds[-1]:
                continue
            test(ds)
    print("finite through deadline", limit, dict(cases))
    cases.clear()
    # Include long tails that actually trigger the different comparisons.
    for a in (2, 3, 5, 10):
        for n in (5*a, 6*a, 7*a, 15*a, 80*a):
            for j in sorted({1, a//2}):
                test([a]*j+[2*n]*(n-j))
                test([a]*j+[3*n]*(n-j))
    test([20]+[200]*99)
    assert all(cases[key] for key in ("global", "exact", "lower", "three dates")), cases
    print("larger examples", dict(cases))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=12)
    args = parser.parse_args()
    constants()
    run(args.limit)
