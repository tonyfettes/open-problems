#!/usr/bin/env python3
"""Check small worst-window splits by independent chronological search."""

import argparse
import sys
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "calendars"))
from verify_theorems import verify_schedule


@cache
def feasible(ds, caps=()):
    """Permit empty dates on the reserved side. With no caps, compact."""
    if min(ds) < 1:
        return False
    bits = (1 << (max((k for k, _ in caps), default=1)-1))-1
    masks = [((1 << (k-1))-1, v) for k, v in caps]

    @cache
    def dfs(todo, past):
        if not todo:
            return True
        if any(due < j for j, (due, _, _) in enumerate(todo, 1)):
            return False
        if all((past & mask).bit_count() < v for mask, v in masks):
            for i, (due, d, rem) in enumerate(todo):
                if i and todo[i] == todo[i-1]:
                    continue
                rest = [(e-1, x, n) for h, (e, x, n) in enumerate(todo) if i != h]
                if rem > 1:
                    rest.append((d, d, rem-1))
                if dfs(tuple(sorted(rest)), ((past << 1)+1) & bits):
                    return True
        if caps:
            return dfs(tuple((e-1, x, n) for e, x, n in todo), (past << 1) & bits)
        return False

    result = dfs(tuple((x, x, 3) for x in ds), 0)
    dfs.cache_clear()
    return result


def subsets(ds, size):
    remaining = Counter(ds)
    for chosen in combinations_with_replacement(sorted(remaining), size):
        cnt = Counter(chosen)
        if cnt <= remaining:
            yield chosen, tuple(sorted((remaining-cnt).elements()))


def passes(left, right, use_density, counts):
    """Enumerate possible window caps by deadline, including non-sharp ones."""
    ds = sorted(set(right))

    def visit(i, prev, d0, caps):
        if i == len(ds):
            shrunk = tuple(d-v for (d, v) in caps for _ in range(right.count(d)))
            counts["caps"] += 1
            if use_density:
                if sum(F(1, x) for x in shrunk) > 1:
                    return False
            elif not feasible(shrunk):
                return False
            counts["reservation searches"] += 1
            return feasible(left, tuple(caps))
        d = ds[i]
        # A maximum occupancy can grow by at most the increase in length.
        for v in range(prev, min(d-1, 3*len(left), prev+d-d0)+1):
            if visit(i+1, v, d, caps+[(d, v)]):
                return True
        return False
    return visit(0, 0, 0, [])


def small(limit):
    counts = Counter()
    for m in range(2, limit+1):
        ds = (2*m,)*m+(2*m+2,)*(m+1)
        for s in range(1, m):
            for left, right in subsets(ds, s):
                counts["even splits"] += 1
                assert not passes(left, right, False, counts), (left, right)
        if m >= 3:
            a = 2*m+1
            ds = (a,)*m+(a+1,)*(m+1)+(2*a,)
            for s in range(1, 4):
                for left, right in subsets(ds, s):
                    counts["odd splits"] += 1
                    assert not passes(left, right, True, counts), (left, right)
    print("exhaustive through", limit, dict(counts), flush=True)


def occupancy(positions, d):
    first = best = 0
    for j, t in enumerate(positions):
        while t-positions[first] >= d:
            first += 1
        best = max(best, j-first+1)
    return best


def check(ds, dates, size):
    assert len(ds) == len(dates)
    marked = {}
    for i, (d, triple) in enumerate(zip(ds, dates)):
        assert len(triple) == 3
        prev = 0
        for t in triple:
            assert t not in marked and 0 < t-prev <= d
            marked[t] = i
            prev = t
    reserved = sorted(t for t in marked if marked[t] < size)
    cost = sum(F(count, d-occupancy(reserved, d))
               for d, count in Counter(ds[size:]).items())
    assert 0 < cost <= 1
    verify_schedule(3, ds, [marked[t] for t in sorted(marked)])


def repeat(cols, period):
    return [(j, j+period, j+2*period) for j in cols]


def calendars(limit):
    counts = Counter()
    for m in range(2, limit+1):
        a, b = 2*m, 2*m+2
        check([a]*m+[b]*(m+1),
              repeat(range(2, a+1, 2), a)+repeat(range(1, b, 2), b), m)
        counts["even"] += 1
        if m >= 3:
            a += 1
            ds = [a, a+1, a+1, 2*a]+[a]*(m-1)+[a+1]*(m-1)
            dates = [(1, 2, a+2), (a, 2*a+1, 3*a+1),
                     (a+1, 2*a+2, 3*a+2), (2*a, 3*a, 4*a)]
            check(ds, dates+repeat(range(3, a), a), 4)
            counts["odd"] += 1
    print("two explicit calendars", dict(counts), flush=True)


def many(limit):
    counts = Counter()
    for h in range(1, limit+1):
        p = h*(h+1)//2
        lower = max(h+h*(h+1)*(h+2)//3, (p+1)*(h+2), 2*(h+p+2))
        for extra in [0, 1, 17]:
            m = (lower+1)//2+extra
            a, b = 2*m, 2*m+2
            ds = list(range(a-h, a))+[a]*(m-h-p-1)+[a+1]*(p+1)+[b]*(m+1)
            assert sum(F(k, d) for d, k in Counter(ds).items()) <= 1
            cols = [1]
            for d in ds[:m]:
                cols.append(cols[-1]+b-d)
            assert cols[-1] == b-2
            dates = [(1, cols[1], b+1)]
            dates += [(cols[i], b+cols[i-1], 2*b+cols[i-2]) for i in range(2, m+1)]
            unused = sorted(set(range(1, b+1))-set(cols))
            check(ds, dates+repeat(unused, b), m)
            for s in range(1, m-p-1):
                t = a-s
                change = (F(s, t*(t+2))-F(p+1, t*(t+1)))
                if s <= p+1:
                    assert s*(h+2) < b
                    change += sum(F(j, t*(t-j)) for j in range(1, h+1))
                assert change > 0
                counts["pure longest cuts"] += 1
            counts["many-class schedules"] += 1
    print("distinct deficits through", limit, dict(counts), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--small", type=int, default=5)
    parser.add_argument("--calendars", type=int, default=100)
    parser.add_argument("--deficits", type=int, default=16)
    args = parser.parse_args()
    small(args.small)
    calendars(args.calendars)
    many(args.deficits)
