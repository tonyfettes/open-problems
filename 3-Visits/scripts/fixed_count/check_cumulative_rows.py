#!/usr/bin/env python3
"""Three permutations by cumulative capacities. See cumulative_rows.md."""

import argparse
import math
import random
import sys
from collections import Counter
from fractions import Fraction
from itertools import accumulate, combinations_with_replacement
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "calendars"))
from verify_theorems import verify_schedule
from check_minimum_minus_two import beta, columns, density


def fits_tail(ds, t):
    n = len(ds)
    return 3*t <= n and all(ds[n-j] >= n+2*t+1-j for j in range(1, 3*t+1))


def construct(ds, audit=False):
    """Sorted input, U,V >= 2, n >= max(7U, 5V+U), density <= beta_n."""
    n = len(ds)
    U, V = n-ds[0], ds[-1]-n
    assert 2 <= min(U, V) and max(7*U, 5*V+U) <= n
    if ds[-2] <= n:
        short = [i for i, d in enumerate(ds) if d < n]
        positions = list(accumulate((n-ds[i] for i in short), initial=1))
        assert positions[-1] <= min(V, ds[0])
        L = n-1
        rows = [[short[0]]+short, short+[L], short[1:]+[L, L]]
        return columns(n, n, positions, rows), "one"

    t = next(j for j in range(V//2, 0, -1) if fits_tail(ds, j))
    return retire_rows(ds, t, audit)


def retire_rows(ds, t, audit=False):
    """Common construction once a sufficiently large retirement is available."""
    n = len(ds)
    V = ds[-1]-n
    assert t >= 1 and 3*t <= ds[0] and fits_tail(ds, t)
    m, Q = n-t, n-t-ds[t]
    start = [i for i in range(t) for _ in range(3)]
    if Q <= 0:
        return start+list(range(t, n))*3, "fixed"

    h = next(j for j in range(3*t+3) if ds[n-1-j] <= n+2*t+1-j)
    P, B, C = 3*t+1-h, V+t, 3*t+2*Q-1
    assert 0 <= h <= 3*t and P >= 1
    assert t*(m+P) > C*P-Q+h*(B-P)
    if audit:
        def value(b):
            return Fraction(m*b, m+b)

        net = sum(value(d-m)*k for d, k in Counter(ds[t:]).items())
        target = Fraction(m*m*(C*P-Q), (m-Q)*(m+P))+h*(value(B)-value(P))
        eps = m*m*max(beta(n)-1, density(ds)-1)
        assert net >= Fraction(t*m*m, m-Q)-eps > target

    short = [i for i in range(t, n-3*t) if ds[i] < m]
    tail = list(range(n-3*t, n))
    other = list(range(n-3*t-1, t+len(short)-1, -1))
    cap = [ds[j]-m for j in other]
    assert len(cap) >= 2*Q and cap[2*Q-1] > 0 and cap[0] <= P
    q = [m-ds[i] for i in short]
    A = list(accumulate(cap, initial=0))
    target = A[2*Q-1]-Q+1
    ends = []
    e = 2*Q
    tight = False
    for i, length in enumerate(q, 1):
        target += length
        end_limit = min(len(cap), m-3*t-i-length)
        assert end_limit >= 2*Q and target <= A[end_limit], (ds, t, i, end_limit)
        while A[e] < target:
            e += 1
        assert A[e-1] < target <= A[e] and e <= end_limit
        tight |= e == end_limit
        ends.append(e)

    def row(step):
        result = []
        pos = 0
        for j, end, length in zip(short, ends, q):
            nxt = end-step*length
            assert pos <= nxt <= len(other)
            result.extend(other[pos:nxt])
            result.append(j)
            pos = nxt
        return result+other[pos:]+tail

    word = start+row(0)+row(1)+row(2)
    return word, "tight" if tight else "moving"


def exhaustive(N):
    total = Counter()
    for n in range(14, N+1):
        unit = math.lcm(*range(n-n//7, n+(n-2)//5+1))
        bound = int(unit*beta(n))
        weights = [0]+[unit//j for j in range(1, n+(n-2)//5+1)]
        for U in range(2, n//7+1):
            for V in range(2, (n-U)//5+1):
                low, high = n-U, n+V
                room = bound-weights[low]-weights[high]
                for mid in combinations_with_replacement(range(low, high+1), n-2):
                    if sum(weights[d] for d in mid) > room:
                        continue
                    ds = [low, *mid, high]
                    word, kind = construct(ds)
                    verify_schedule(3, ds, word)
                    total[kind] += 1
    print("through", N, "total", sum(total.values()), dict(total), flush=True)


def sample(trials):
    rng = random.Random(382)
    total = Counter()
    for _ in range(trials):
        U = rng.randint(2, 100)
        V = rng.choice([2, 3, U, rng.randint(2, 200)])
        n = max(7*U, 5*V+U)+rng.choice([0, 0, 1, rng.randrange(500)])
        # For fixed low and high groups, take the largest possible number
        # of low tasks. Keep a specified pair of extremes.
        X, Y = rng.randint(1, U), rng.randint(1, V)
        s = rng.randint(1, min(3, U))
        w = rng.randint(1, min(5, V))
        k = n-s-w
        room = beta(n)-Fraction(s, n-U)-Fraction(w, n+V)-Fraction(k, n+Y)
        count = min(k, int(room/(Fraction(1, n-X)-Fraction(1, n+Y))))
        assert count >= 0
        ds = [n-U]*s+[n-X]*count+[n+Y]*(k-count)+[n+V]*w
        assert density(ds) <= beta(n)
        word, kind = construct(ds, audit=True)
        verify_schedule(3, ds, word)
        total[kind] += 1
    print("seed 382", sum(total.values()), dict(total))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", type=int, default=21)
    parser.add_argument("--trials", type=int, default=1000)
    args = parser.parse_args()
    exhaustive(args.all)
    sample(args.trials)
