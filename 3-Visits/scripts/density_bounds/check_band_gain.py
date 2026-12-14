#!/usr/bin/env python3
"""Exact regression checks and a calendar constructor for band_gain.md."""

import argparse
import heapq
import math
import random
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "fixed_count"))
from check_cumulative_rows import density, fits_tail, retire_rows
from check_scaled_bands import band, verify_schedule

K = F(13, 12)


def stats_for(ds, A):
    """Return the slot rate, dispersion and saving in virtual dates."""
    assert A <= ds[0] <= ds[-1] <= K*A
    n, rho = len(ds), density(ds)
    H = n/rho
    mu = sum(k*max(0, 1-H/d) for d, k in Counter(ds).items())
    assert mu*2 == sum(k*abs(1-H/d) for d, k in Counter(ds).items())
    assert mu <= F(n, 48)
    L = max(F(0), (mu-F(15, 13))/8)
    return rho+2/A-L/(K*A), mu, L


def group_word(ds, A, counts):
    rate, mu, L = stats_for(ds, A)
    n, rho = len(ds), density(ds)
    b = [math.ceil(rho*d-L) for d in ds]
    assert all(rate*d-2 >= rho*d-L for d in set(ds))
    if not L:
        counts["zero"] += 1
        word = band(b, Counter())
    else:
        assert 1 <= b[0] and n >= 56 and 384*L+F(720, 13) <= n
        assert 25*(n-b[0]) <= 2*n and 500*(b[-1]-n) <= 51*n
        assert sum(d >= n+2*math.ceil(3*L) for d in b) >= 3*math.ceil(3*L)
        t = next(i for i in range((b[-1]-n)//2, 0, -1) if fits_tail(b, i))
        assert t >= 3*L
        assert density(b)-1 <= L/(rho*ds[0]-L)
        word, mode = retire_rows(b, t, audit=True)
        counts[mode] += 1
        counts["above one"] += density(b) > 1
    verify_schedule(3, b, word)
    return rate, word


def quota_merge(groups):
    """Match the finite unit segments by earliest deadline first."""
    assert sum(r for r, w in groups) <= 1
    todo, ready = [], []
    offset = 0
    for index, (rate, word) in enumerate(groups):
        assert rate > 0
        p, q = rate.numerator, rate.denominator
        for h, j in enumerate(word, 1):
            todo.append(((h-1)*q//p+1, (h*q+p-1)//p, index, h, offset+j))
        offset += len(word)//3
    todo.sort(reverse=True)
    prefix = [0]*len(groups)
    day = 0
    out = []
    while todo or ready:
        day += 1
        if not ready:
            day = max(day, todo[-1][0])
        while todo and todo[-1][0] <= day:
            release, due, i, h, j = todo.pop()
            heapq.heappush(ready, (due, i, h, j))
        due, i, h, j = heapq.heappop(ready)
        prefix[i] += 1
        assert h == prefix[i] and day <= due
        out.append(j)
    return out


def grid(ds):
    """Skip empty intervals. Use exact rational endpoints."""
    A = F(ds[0])
    at = 0
    while at < len(ds):
        right = A*K
        end = at
        while end < len(ds) and ds[end] < right:
            end += 1
        if end > at:
            yield A, ds[at:end]
        at = end
        A = right


def check_lift(ds, counts):
    groups = [group_word(sub, A, counts) for A, sub in grid(ds)]
    cost = sum(rate for rate, word in groups)
    assert cost <= 1
    word = quota_merge(groups)
    verify_schedule(3, ds, word)
    counts["lifts"] += 1
    counts["input above one"] += density(ds) > 1


def spacing(ds):
    """Verify the dispersion lower bound by the maximum multiplicity."""
    M = max(Counter(ds).values())
    n, rho = len(ds), density(ds)
    H = n/rho
    deviation = sum(k*abs(d-H) for d, k in Counter(ds).items())
    assert deviation*4*M >= n*(n-M)
    # No estimate is needed from a bin beyond its own maximum.
    for A, sub in grid(ds):
        B = K*A
        rate, mu, L = stats_for(sub, A)
        bound = density(sub)**2/(8*M*K*K)-len(sub)/(8*B**2)
        assert mu/B >= bound


def regressions():
    assert (1-F(259, 34000))**2*34000 > 16*K*K*(8*222+1)
    assert K**15 > F(13, 4)
    assert F(13, 12)+F(1, 56) < F(551, 500)
    assert F(551, 500)*25 < F(6, 5)*23
    counts = Counter()
    check_lift([8640]*4500+[9359]*4500, counts)
    assert counts["input above one"] == 1
    check_lift([90]*10+[96]*10+[104]*15+[195]*70+[2000]*10, counts)
    check_lift([400, 420, 420, 10**30, 10**90], counts)
    print("fixed", dict(counts), flush=True)


def samples(trials):
    rng = random.Random(382)
    counts = Counter()
    for i in range(trials):
        n = rng.randint(5, 1200)
        A = rng.randint(12, 15000)
        width = A//12
        k = rng.randint(1, n-1)
        if i % 3 == 0:
            ds = [A]*k+[A+width]*(n-k)
        else:
            values = [A, A+width]+[A+rng.randrange(width+1) for _ in range(6)]
            ds = sorted(rng.choices(values, k=n))
        group_word(ds, F(A), counts)
        spacing(ds)
        if i % 10 == 0:
            # Seven disjoint occupied intervals with unused days.
            x = rng.randrange(200, 2000)
            sub = sorted(rng.choices([x, x+x//20, 2*x, 3*x, 4*x, 6*x, 10*x, 16*x],
                                     k=x))
            check_lift(sub, counts)
    print("seed 382", trials, dict(counts))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=200)
    args = parser.parse_args()
    regressions()
    samples(args.trials)
