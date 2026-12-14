#!/usr/bin/env python3
"""Construct and test the additional cases in minimum_minus_two.md.

Input to construct() is sorted, with minimum n-2, maximum in [n+2,3n-3],
and density at most beta_n. Its labels are zero-based, dates one-based.
"""

import argparse
import math
import random
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "calendars"))
from verify_theorems import verify_schedule


def beta(n):
    return 1 + Fraction(2, n ** 3 - n)


def density(ds):
    return sum(Fraction(k, d) for d, k in Counter(ds).items())


def columns(n, width, special, rows, tail=()):
    """Fill untouched columns with stationary tasks, in increasing ID order."""
    used = set(tail).union(*rows)
    rest = [i for i in range(n) if i not in used]
    assert len(rest) + len(special) == width
    word = []
    for row in rows:
        assigned = dict(zip(special, row, strict=True))
        still = iter(rest)
        for p in range(1, width + 1):
            word.append(assigned[p] if p in assigned else next(still))
    return word + list(tail)


def construct(ds):
    n = len(ds)
    p = n - 2
    assert n >= 4 and ds == sorted(ds) and ds[0] == p and n + 2 <= ds[-1] <= 3*n-3
    a = ds.count(p)
    b = ds.count(p+1)
    m = n-a-b
    assert a and m >= 2
    # C[1],...,C[m] are in nonincreasing deadline order.
    C = [None] + list(range(n-1, a+b-1, -1))
    c = [None] + [ds[j]-n for j in C[1:]]

    if m == 2:
        Q = p+1
        X, Y = C[2], C[1]
        assert a < p and ds[X] > Q+a and ds[Y] > 2*(Q+a)
        A = list(range(a))
        return columns(n, Q, range(1, a+2),
                       [[0]+A, A+[X], A[1:]+[Y, X]], [X, Y, Y]), "two"

    if c[2] == 0:
        short = list(range(a+b))
        pos = [1]
        for j in short:
            pos.append(pos[-1] + n-ds[j])
            assert pos[-1] <= ds[j]
        L = C[1]
        assert pos[-1] <= c[1]
        return columns(n, n, pos, [[0]+short, short+[L], short[1:]+[L, L]]), "one"

    if m == 3 and not b:
        A, B, D = reversed(C[1:])
        assert ds[A] >= 2*p and ds[B] >= 2*p+1 and ds[D] >= 3*p
        return columns(n, p, [1, 2], [[0, 0], [0, A], [B, D]],
                       [A, A, B, D, B, D]), "three"

    R = m-1 if b else m-2
    assert R >= 2
    cap = [min(c[1]-2, c[2]+1)] + [1+c[i] for i in range(3, R+1)]
    if a-1 > sum(cap):
        assert m == 4 and not b
        A, B, L, H = reversed(C[1:])
        if ds[H] <= 2*p:
            assert ds[A] == ds[H] == 2*p
            u, v = 1, 2
            first = [L, H]
            branch = "equal"
        else:
            assert ds[L] <= 2*p-3
            x, y, z = (2*p - ds[j] for j in (A, B, L))
            u = 1+x
            v = u+z
            assert u <= p-x and v <= p-y and ds[H] >= 2*p+z
            first = [H, L]
            branch = "swap"
        return columns(n, p, [u, v], [first, [A, B], [L, H]],
                       [A, B, L, H, A, B]), branch

    # One task finishes in row one. Lay out the n-1 pairs' second
    # dates in row two, with one vacancy in its penultimate position.
    row = [C[2]]
    next_a = 1
    for r, size in zip([1]+list(range(3, R+1)), cap, strict=True):
        take = min(a-next_a, size)
        row.extend(range(next_a, next_a + take))
        next_a += take
        row.append(C[r])
    assert next_a == a
    if b:
        row.extend(range(a, a+b))
    else:
        row.append(C[m-1])
    row.extend([None, C[m]])
    assert len(row) == n
    q = {job: t for t, job in enumerate(row, 1) if job is not None}
    assert len(q) == n-1 and 0 not in q
    assert q[C[1]] <= c[1] and q[C[2]] <= c[2]
    word = [None] * (3*n+1)

    def visit(day, job):
        assert 1 <= day <= 3*n and word[day] is None
        word[day] = job

    def h(j):
        return n-ds[j]

    for t in (1, 2, 3):
        visit(t, 0)
    for job in q:
        visit(n+q[job], job)
    for j in range(1, a+b):
        t = q[j]+h(j)
        assert 4 <= t <= ds[j]
        visit(t, j)
    free = [t for t in range(4, n+1) if word[t] is None]
    for j, t in zip(sorted(C[3:], key=lambda i: q[i]+h(i)), free, strict=True):
        assert q[j]+h(j) <= t
        visit(t, j)
    extra = [2*n-1]+list(range(2*n+1, 3*n-1))
    for j, t in zip(sorted(q, key=lambda i: q[i]-h(i)), extra, strict=True):
        assert t <= 2*n+q[j]-h(j)
        visit(t, j)
    visit(3*n-1, C[1])
    visit(3*n, C[2])
    return word[1:], "runs_b" if b else "runs"


def profiles(n, frontier):
    """All sorted profiles in the test range, optionally only minimal ones."""
    p, high = n-2, 3*n-3
    unit = math.lcm(n**3-n, *range(p-1, high+1))
    budget = unit + 2*(unit//(n**3-n))
    weight = [0] + [unit//i for i in range(1,high+1)]
    ds = [p]*n

    def extend(i, lo, rem):
        r = n-i
        if r*weight[high] > rem:
            return
        available = rem - (r-1)*weight[high]
        lo = max(lo, (unit+available-1)//available)
        if r == 1:
            for last in range(max(lo, n+2), high+1):
                if frontier and weight[last-1] <= rem:
                    break
                assert weight[last] <= rem
                ds[i] = last
                yield ds.copy()
            return
        for d in range(lo, high+1):
            if frontier and (r-1)*weight[d]+weight[d-1] <= rem:
                break
            ds[i] = d
            yield from extend(i+1, d, rem-weight[d])

    yield from extend(1, p, budget-weight[p])


def random_profile(rng):
    n = rng.randint(10, 500)
    p = n-2
    m = rng.randint(3, n-1)
    b = rng.choice([0, rng.randrange(n-m)])
    a = n-b-m
    # Increase a common lower bound on the donors until the ceiling holds.
    ds = [p]*a + [p+1]*b
    donors = [rng.randint(n, n+rng.choice([0, 1, 2, 3, n//4, n])) for _ in range(m)]
    donors[-1] = rng.randint(n+2, 3*n-3)
    room = beta(n) - density(ds)
    if room < Fraction(m, 3*n-3):
        return None
    counts = Counter(donors)
    lo, hi = n-1, 3*n-3
    while hi-lo > 1:
        mid = (lo+hi)//2
        if sum(Fraction(k, max(d, mid)) for d, k in counts.items()) <= room:
            hi = mid
        else:
            lo = mid
    return ds + sorted(max(hi,d) for d in donors)


def check(stream):
    counts = Counter()
    for ds in stream:
        if ds is None:
            continue
        word, branch = construct(ds)
        verify_schedule(3, ds, word)
        counts[branch] += 1
    print(sum(counts.values()), dict(sorted(counts.items())), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", type=int, default=8, dest="full")
    parser.add_argument("--frontier", type=int, default=10)
    parser.add_argument("--trials", type=int, default=500)
    parser.add_argument("--seed", type=int, default=382)
    args = parser.parse_args()
    assert __debug__, "use Python with assertions enabled"
    for n in range(4, max(args.full, args.frontier)+1):
        method = n > args.full
        print("frontier" if method else "all", n, end=" ")
        check(profiles(n, method))
    for ds, expected in [
            ([2, 4, 6, 9], "three"),
            ([14]*12+[25, 25, 25, 45], "swap"),
            ([14]*12+[28]*4, "equal")]:
        assert density(ds) <= beta(len(ds))
        word, branch = construct(ds)
        assert branch == expected
        verify_schedule(3, ds, word)
    rng = random.Random(args.seed)
    print("seed", args.seed, end=" ")
    check(random_profile(rng) for _ in range(args.trials))


if __name__ == "__main__":
    main()
