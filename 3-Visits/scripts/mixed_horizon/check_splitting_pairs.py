#!/usr/bin/env python3
"""Replay the date split, the shorter-return construction and mixed restorations."""

import argparse
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import ceil, floor
from pathlib import Path
from random import Random

from check_second_visit_exchange import audit, core, restore

HERE = Path(__file__).resolve()
sys.path.insert(0, str(HERE.parents[3] / "2-Visits" / "scripts"))
sys.path.insert(0, str(HERE.parents[1] / "fixed_count"))
from shorter_returns import density, schedule
from check_wrapped_rows import band


def compress(rows):
    dates = sorted(t for row in rows for t in row)
    assert len(set(dates)) == len(dates)
    rank = {t: j for j, t in enumerate(dates, 1)}
    return [tuple(rank[t] for t in row) for row in rows]


def split(ds, counts, g, stats):
    """Triples first in deadline order. Return None outside the implemented tests."""
    m = counts.count(3)
    assert 0 < m < len(ds) and counts[:m] == [3]*m and 0 < g < 1
    h = [floor((1-g)*d) for d in ds[:m]]
    f = [ceil(g*d) for d in ds[m:]]
    if not h[0] or density(h) > 1 or density(f) > 1:
        return None
    if (m-h[0] > 1 and h[-1]-m > 1 and
            (5*(m-h[0])+3*(h[-1]-m) > m+3 or 7*h[-1] > 9*(h[0]+1))):
        return None
    q = len(f)
    if min(f) == max(f) == q:
        singles = [i for i, a in enumerate(counts[m:]) if a == 1]
        pairs = [i for i, a in enumerate(counts[m:]) if a == 2]
        if not singles and any(g*d != q for d in ds[m:]):
            return None
        secondary = [[] for _ in f]
        for j, i in enumerate(singles + pairs + pairs, 1):
            secondary[i].append(j)
        stats["equal with singles" if singles else "exact pairs"] += 1
    else:
        secondary = [row[:a] for row, a in zip(schedule(f), counts[m:], strict=True)]
        stats["shorter returns"] += 1
    audit(compress(secondary), f, counts[m:])
    rows = [[] for _ in h]
    for t, i in enumerate(band(h, Counter()), 1):
        rows[i].append(t)
    audit(rows, h, counts[:m])
    physical = [tuple(ceil(j/(1-g)) for j in row) for row in rows]
    physical.extend(tuple(1+floor((j-1)/g) for j in row) for row in secondary)
    for d, row in zip(ds, physical, strict=True):
        last = 0
        for t in row:
            assert 1 <= t-last <= d
            last = t
    result = compress(physical)
    audit(result, ds, counts)
    stats["calendars"] += 1
    stats["smaller rate"] += g < density(ds[m:])
    stats["unequal triples"] += ds[0] != ds[m-1]
    stats["floor fails"] += not min(floor(g*d) for d in ds[m:]) or (
        density(floor(g*d) for d in ds[m:]) > 1)
    return result


def small(limit, stats):
    # All single-class triple groups with up to four smaller or larger
    # tasks of demand two or one, in arbitrary deadline order relative to W.
    for q in range(1, 5):
        for rest in combinations_with_replacement(range(2, limit+1), q):
            g = density(rest)
            if g >= 1:
                continue
            for w in range(2, limit+1):
                for m in range(1, floor(w*(1-g))+1):
                    ds = (w,)*m + rest
                    for b in range(q+1):
                        counts = [3]*m+[2]*b+[1]*(q-b)
                        assert split(ds, counts, g, stats) is not None


def full(ds, stats, expected=False):
    counts, tail = core(ds)
    m = counts.count(3)
    k = len(ds)-counts.count(0)
    if not 0 < m < k:
        return
    g = density(ds[m:k])
    rates = [g]
    if m < ds[0] and g > 1-F(m, ds[0]):
        rates.append(1-F(m, ds[0]))
    for rate in rates:
        rows = split(ds[:k], counts[:k], rate, stats)
        if rows is not None:
            restore(ds, rows + [()]*(len(ds)-k), tail, Counter())
            stats["restored beyond three rows"] += sum(counts) > 3*ds[0]
            return
    assert not expected and (ds[m-1] != ds[0] or density(ds) > 1)
    stats["outside tests"] += 1


def seeded(trials, stats):
    rng = Random(783192)
    for i in range(trials):
        w = rng.randint(15, 92)
        r = rng.randint(3, 3*w//5)
        m = w-r
        b = (3*r)//2+1
        t = 3*m+2*b
        high = (2*t-2)//3
        ds = [w]*m
        if i % 2:
            ds[1:] = sorted(rng.randint(w, w+w//5) for _ in range(m-1))
        low = max((t+b)//2, ceil(b/(1-density(ds))))
        assert low <= high
        rest = [rng.randint(low, high) for _ in range(b)]
        ds += sorted(rest)
        assert density(ds) <= 1 and core(ds)[0] == [3]*m+[2]*b
        full(ds, stats, i % 2 == 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=8)
    parser.add_argument("--trials", type=int, default=50)
    args = parser.parse_args()
    cases = Counter()
    assert split([4, 4, 4, 4], [3, 3, 2, 2], F(1, 2), cases)
    assert split([4, 4, 3, 4], [3, 3, 2, 1], F(1, 2), cases)
    assert split([4, 4, 3, 4], [3, 3, 2, 2], F(1, 2), cases) is None
    for ds in ([12]*9+[23]*5+[36], [6, 7, 7, 11, 11, 12, 12, 13, 13],
               [5, 5, 5, 6, 9, 10]):
        full(ds, cases)
    assert cases["outside tests"] == 1 and cases["restored beyond three rows"] == 2
    print("targeted", dict(sorted(cases.items())))
    cases = Counter()
    small(args.limit, cases)
    print("small", dict(sorted(cases.items())))
    cases = Counter()
    seeded(args.trials, cases)
    print("seeded", dict(sorted(cases.items())))


if __name__ == "__main__":
    main()
