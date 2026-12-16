#!/usr/bin/env python3
"""Construct and check two visits with return bounds one below the first bounds."""

import argparse
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from math import ceil, lcm
from random import Random


def density(ds):
    return sum(Fraction(1, d) for d in ds)


def assign(rows, tasks, ds, events):
    m = len(rows)
    end = rows[-1]
    if 2 * m <= end:
        events["thin"] += 1
        return tasks
    alpha = density(ds[i] for i in tasks)
    beta = end * alpha - m
    k = int(beta) + (alpha < 1)
    eta = beta - k + 1
    assert 1 <= k <= end-m and 0 <= eta <= 1
    events["heavy"] += 1
    total = 0
    chosen = {}
    last = 0
    for row, job in zip(rows, tasks, strict=True):
        g = end - ds[job]
        if g < k:
            break
        total += g
        e = (total - (alpha == 1)) // k + 1
        if k > 1:
            if (k-1)*e + eta*end < total:
                events["second slope"] += 1
            e = max(e, ceil((total - eta*end)/(k-1)))
        assert last < e <= ds[job] and (k-1)*e + eta*end >= total
        last = e
        chosen[max(row, e)] = job
    rest = iter(tasks[len(chosen):])
    result = [chosen[p] if p in chosen else next(rest) for p in rows]
    # Check the strict intermediate inequality at each jump, independently
    # of the two kinds of contributions used to prove it.
    relative = sorted(p+ds[i]-end for p, i in zip(rows, result, strict=True))
    for count, x in enumerate(relative, 1):
        v = max(1, x)
        if v < end:
            assert count < beta + alpha*v + 1-alpha
    return result


def schedule(ds, events=None):
    """Give each label its two dates after compression, in input order."""
    if events is None:
        events = Counter()
    n = len(ds)
    if not n:
        return ()
    if any(d <= 0 for d in ds) or density(ds) > 1 or min(ds) == max(ds) == n:
        raise ValueError("outside the shorter-return guarantee")
    order = sorted(range(n), key=ds.__getitem__)
    rows = [ds[i] for i in order]
    for i in range(n-2, -1, -1):
        rows[i] = min(rows[i], rows[i+1]-1)
    assigned = []
    start = 0
    for j in range(1, n+1):
        if j == n or rows[j-1] + 1 != rows[j]:
            assigned.extend(assign(rows[start:j], order[start:j], ds, events))
            start = j
    dates = {p: i for p, i in zip(rows, assigned, strict=True)}
    assert len(dates) == n and all(1 <= p <= ds[i] for p, i in dates.items())
    due = sorted((p+ds[i]-1, i) for p, i in dates.items())
    u = 1
    for j, (limit, i) in enumerate(due, 1):
        assert bisect_right(rows, limit) + j <= limit
        while u in dates:
            u += 1
        dates[u] = i
        u += 1
    result = [[] for _ in ds]
    for t, p in enumerate(sorted(dates), 1):
        result[dates[p]].append(t)
    return tuple(map(tuple, result))


def audit(ds, events):
    rows = schedule(ds, events)
    assert sorted(p for row in rows for p in row) == list(range(1, 2*len(ds)+1))
    for d, (p, q) in zip(ds, rows, strict=True):
        assert 1 <= p <= d and 1 <= q-p < d
    events["calendars"] += 1
    events["equal density"] += density(ds) == 1


def exhaustive(n, events):
    """All sorted eligible instances in [2, 2n-2], without domination pruning."""
    hi = 2*n-2
    den = lcm(*range(1, hi+1))
    weights = [0] + [den//d for d in range(1, hi+1)]

    def visit(ds, low, rem):
        k = n-len(ds)
        if k == 0:
            if ds[0] != n or ds[-1] != n:
                audit(ds, events)
            return
        for d in range(low, hi+1):
            if rem >= weights[d] + (k-1)*weights[hi]:
                visit(ds+(d,), d, rem-weights[d])

    visit((), 2, den)


def random_lists(trials, rng):
    for i in range(trials):
        n = rng.randint(3, 110)
        if i % 4 == 0:
            ds = [n-1, max(6, n+2)] + [n]*(n-2)
        elif i % 4 == 1:
            x = rng.randint(1, n-1)
            ds = [x]*x
            while len(ds) < n:
                index = rng.randrange(len(ds))
                d = ds[index]
                ds[index:index+1] = [2*d, 2*d]
        else:
            weights = [rng.randint(1, n) for _ in range(n)]
            total = sum(weights)
            ds = [(total+x-1)//x for x in weights]
        if min(ds) == max(ds) == n:
            ds[-1] += 1
        rng.shuffle(ds)
        yield ds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=7)
    parser.add_argument("--trials", type=int, default=100)
    args = parser.parse_args()
    tests = Counter()
    for ds in ([2], [4, 5, 5, 5, 7], [11]*4+[14]*8+[16],
               [44]*5+[49]*28+[50]*15+[67], [6, 6]+[9]*6, [2, 3, 7, 10**30]):
        audit(ds, tests)
    for n in range(1, 33):
        try:
            schedule([n]*n)
        except ValueError:
            continue
        raise AssertionError("missed the equal-deadline exception")
    print("targeted", dict(sorted(tests.items())))
    small = Counter()
    for n in range(2, args.size+1):
        exhaustive(n, small)
    print("all", dict(sorted(small.items())))
    larger = Counter()
    for ds in random_lists(args.trials, Random(832407)):
        audit(ds, larger)
    print("random", dict(sorted(larger.items())))


if __name__ == "__main__":
    main()
