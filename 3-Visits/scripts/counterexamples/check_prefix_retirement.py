#!/usr/bin/env python3
"""Integer and rational checks of retiring a scaled prefix after three visits."""

import argparse
import math
import random
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "calendars"))
from verify_theorems import verify_schedule


def density(ds):
    return sum(F(m, d) for d, m in Counter(ds).items())


def independent(ds):
    """Small exact scheduler, independent of the claim being checked."""
    rem = [3]*len(ds)
    due = list(ds)
    word = []

    def solve(t):
        if t > 3*len(ds):
            return True
        todo = sorted((due[i], ds[i], i) for i, r in enumerate(rem) if r)
        if any(d < t+j for j, (d, _, _) in enumerate(todo)):
            return False
        for d, x, i in todo:
            word.append(i)
            rem[i] -= 1
            due[i] = t+x
            if solve(t+1):
                return True
            word.pop()
            rem[i] += 1
            due[i] = d
        return False

    assert solve(1), ds
    verify_schedule(3, ds, word)
    return word


def transform(ds, k):
    p = density(ds[:k])+F(1, ds[0])
    assert 0 < p < 1
    left = [int(p*d) for d in ds[:k]]
    right = [d-min(3*k, math.ceil(p*d)) for d in ds[k:]]
    assert min(left) > 0 and density(left) < 1
    return p, left, right


def exhaustive(limit):
    cases = Counter()
    for n in range(2, limit+1):
        for ds in combinations_with_replacement(range(2, 2*limit+1), n):
            if density(ds) > 1:
                continue
            a = ds[0]
            for k in range(1, n):
                cases["cuts"] += 1
                S, v = a*density(ds[:k]), F(a, ds[k])
                if S+1+v >= a:
                    cases["small tail"] += 1
                    continue
                p, left, right = transform(ds, k)
                assert min(right) > 0
                if density(right) > 1:
                    cases["over one"] += 1
                    y = [F(a, d) for d in ds[k:]]
                    loss = sum(x*max(0, S-3*k*x) for x in y)
                    assert loss < (1+v)*a
                    continue
                cases["constructed"] += 1
                L, R = independent(left), independent(right)
                busy = {math.ceil(h/p): i for h, i in enumerate(L, 1)}
                assert len(busy) == len(L)
                word, j = [], 0
                for t in range(1, max(max(busy), 3*n)+1):
                    if t in busy:
                        word.append(busy[t])
                    elif j < len(R):
                        word.append(k+R[j])
                        j += 1
                assert len(word) == 3*n
                verify_schedule(3, ds, word)
                if any(d-3*k > int((1-p)*d) for d in ds[k:]):
                    cases["released slots"] += 1
    print("small through", limit, dict(cases), flush=True)


def profile(ds, counts):
    """Check the algebra at n >= 4a+90 and confirm an actual split."""
    n, a = len(ds), ds[0]
    T = F(n, a)
    assert n >= 4*a+90 and T < F("4.89") and ds[-1] <= 3*n-3
    if density(ds) > 1:
        return
    y = [F(a, d) for d in ds]
    B = {z: (3 if 2*z < 1 else 2)*z*z for z in set(y)}
    if sum(B[z] for z in y) <= a:
        return
    k = max(j for j in range(1, n) if T*y[j-1] >= 1+F(3*j, 2*a))
    v = max(y[k], (1+F(3*k, 2*a))/T)
    q, u = T*v-1, 1/v
    ell = int((T-u)*a)
    w = y[-ell]
    H, L = sum(y[:k])/k, sum(y[-ell:])/ell
    assert q > F(1, 5) and v > F(3, 11) and k+ell <= n
    assert 2*a*q/3-1 < k <= 2*a*q/3
    assert k > F(37, 40)*2*a*q/3 and ell > F(197, 200)*(T-u)*a
    P = {z: B[z]/3-(v+w)*z+v*w for z in B}
    for z in P:
        assert P[z] <= max(0, v*(w-z), (z-v)/2)
    assert a*(F(1, 3)-v-w+T*v*w) < sum(P[z] for z in y) <= (
        k*(H-v)/2+ell*v*(w-L)) <= a*q*(H-v+3*w-3*L)/3
    assert (u-2)**2+T-4 >= 3*T*q*u*(u+1)*a/(k*ell)
    assert H-3*L >= 3*T*(1+v)*a/(k*ell)
    assert sum(z*max(0, k*(H-3*z)) for z in y[k:]) >= (1+v)*a
    p, left, right = transform(ds, k)
    assert density(right) <= 1
    counts["profiles"] += 1
    counts["at threshold" if v > y[k] else "at next rank"] += 1
    counts["retirement needed"] += density([int((1-p)*d) for d in ds[k:]]) > 1


def large(trials):
    rng = random.Random(382)
    counts = Counter()
    for _ in range(trials):
        a = rng.randint(110, 500)
        n = rng.randint(4*a+90, 489*a//100)
        x = rng.randint(a//3, 3*a//4)
        y = rng.randint(0, a//2)
        d = rng.choice([a, a+1, (a*6)//5, 2*a+1])
        e = rng.choice([2*a+1, 3*a, 4*a])
        f = rng.randint(6*a, 3*n-3)
        profile([a]+[d]*(x-1)+[e]*y+[f]*(n-x-y), counts)
    print("seed 382", trials, dict(counts))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=6)
    parser.add_argument("--trials", type=int, default=500)
    args = parser.parse_args()
    assert F(9, 2)*F(40, 37)*F(200, 197)*F("4.89")*F(616, 169) < 89
    exhaustive(args.limit)
    large(args.trials)
