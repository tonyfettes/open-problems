#!/usr/bin/env python3
"""Check sharp changes to the latest reservation set on (3b)^(2b),(6b)^(2b)."""

import argparse
import sys
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "calendars"))
from verify_theorems import verify_schedule


def latest(ds):
    p = list(ds)
    for i in reversed(range(len(ds)-1)):
        p[i] = min(p[i], p[i+1]-1)
    return p


def scores(old, new):
    assert len(set(new)) == len(old) == len(new)
    gaps = [abs(x-y) for x, y in zip(old, sorted(new), strict=True)]
    return len(set(old)-set(new)), max(gaps), sum(gaps)


def target(b):
    return b, (b+1)//2, (b*b+1)//2


def witness(b):
    a, r = 3*b, b//2
    ds = [a]*(2*b)+[2*a]*(2*b)
    fast = [*range(1, 2*b-r+1), *range(a-r+1, a+1)]
    slow = [i for i in range(1, a+1) if i not in fast]
    dates = {}
    for i, j in enumerate(fast):
        for row in range(3):
            dates[row*a+j] = i
    for i, j in enumerate(slow):
        for row in range(6):
            dates[row*a+j] = 2*b+i+(row%2)*b
    representatives = [*range(r+1, b+1), *slow, *range(a+1, a+r+1),
                       *range(a+b+1, 2*a+1)]
    assert sorted(dates[t] for t in representatives) == list(range(4*b))
    assert scores(latest(ds), representatives) == target(b)
    verify_schedule(3, ds, [dates[t] for t in sorted(dates)])


def exhaustive(b):
    """Test every choice of short positions and representatives after rigidity."""
    a = 3*b
    old = latest([a]*(2*b)+[2*a]*(2*b))
    best = (10000,)*3
    count = 0
    # Use a relaxation. For a long label the options
    # are all of its forced dates through 3a and any date after 3a.
    for fast in combinations(range(1, a+1), 2*b):
        slow = [j for j in range(1, a+1) if j not in fast]
        options = [(j, j+a, j+2*a) for j in fast]
        options.extend((j, j+2*a, None) for j in slow)
        options.extend((j+a, None) for j in slow)
        for choice in product(*options):
            # The earliest distinct late positions minimize both sorted
            # distances, since the old dates are all at most 2a.
            new = [x for x in choice if x is not None]
            new.extend(range(3*a+1, 3*a+1+choice.count(None)))
            result = scores(old, new)
            best = tuple(map(min, best, result))
            count += 1
    print("b", b, "relaxed choices", count, "minimum changes, maximum, total", best)
    assert best == target(b)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=2)
    parser.add_argument("--witness", type=int, default=200)
    args = parser.parse_args()
    for b in range(1, args.limit+1):
        exhaustive(b)
    for b in range(1, args.witness+1):
        witness(b)
    print("schedules and representatives through b", args.witness)
