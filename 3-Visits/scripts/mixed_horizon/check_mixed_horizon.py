#!/usr/bin/env python3
"""Construct the schedule in mixed_horizon.md and restore the omitted visits."""

import argparse
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from random import Random

from check_second_visit_exchange import audit, core, restore


def density(ds):
    return sum((Fraction(n, d) for d, n in Counter(ds).items()), Fraction())


def columns(width, a, b, events):
    """Rows of width W. Return triples, pairs and singleton dates separately."""
    p = width - a
    u = (width + 1) // 2
    g = b - p
    c = p - 2*g
    assert 0 < g and c >= 0
    pairs, singles, used = [], [], set()
    for i in range(1, g + c//2 + 1):
        j = u + i
        used.update((i, j))
        if i <= g:
            pairs.append((i, width + j))
        else:
            singles.extend((i, width + j))
        pairs.extend(((j, 2*width+i), (width+i, 2*width+j)))
    if c % 2:
        events["one column left"] += 1
        assert u not in used
        used.add(u)
        singles.append(u)
        pairs.append((width+u, 2*width+u))
    triples = [(j, width+j, 2*width+j) for j in range(1, width+1) if j not in used]
    return triples, pairs, sorted(singles)


def shift(width, fast, b, singles, events, full_bound):
    """Using marked singletons, postpone second dates of the longest triples."""
    a = len(fast)
    p = width - a
    q = p - b
    assert q >= 0 and len(singles) == b + 3*q
    stop = 2*width + q + 1
    marks = set()
    for d in reversed(singles):
        stop = min(stop-1, d)
        assert stop > 0
        marks.add(stop)
    late = [t for t in range(2*width+1, 2*width+q+1) if t not in marks]
    h = len(late)
    if full_bound:
        assert not h
    if h:
        events["shift"] += 1
        events["separated late dates"] += (late[-1] - late[0] + 1 > h)
        events["more than one shift"] += (h > 1)
        events["unequal shifted limits"] += (fast[-h] != fast[-1])
    assert h <= a and 2*h <= width
    triples = [(p+i, width+p+i, 2*width+p+i) for i in range(1, a-h+1)]
    f = width - h
    for i, t in enumerate(late, 1):
        d = fast[a-h+i-1]
        assert bisect_right(singles, t-1) == t-1 - (2*a+b-h+i-1)
        assert all(t+j-i <= d+fast[a-h+j-1] for j in range(i, h+1))
        f = max(f+1, t-d)
        assert width-h+i <= f <= min(d, width+q-h+i)
        events["first after W"] += (f > width)
        triples.append((f, t, 3*width-h+i))
    occupied = {t for row in triples for t in row}
    v = (3*width+1)//2
    slots = [t for t in range(2*width+q-v+1, 3*width-v+1) if t not in occupied]
    assert len(slots) >= b
    pairs = [(t, 2*width+q+i) for i, t in enumerate(slots[:b], 1)]
    occupied.update(t for row in pairs for t in row)
    free = [t for t in range(1, 3*width+1) if t not in occupied]
    assert all(t in marks for t in free if t > 2*width)
    return triples, pairs, free


def mixed(ds, width, events, full_bound=False):
    """Use dummy singles of deadline 3W to fill any spare capacity."""
    assert ds == sorted(ds) and ds[0] >= width
    assert full_bound or density(ds) <= 1
    a = bisect_right(ds, (3*width-1)//2)
    b = bisect_right(ds, 2*width) - a
    n = bisect_right(ds, 3*width)
    pad = 3*width - 2*a - b - n
    assert pad >= 0
    singles = ds[a+b:n] + [3*width]*pad
    if full_bound and a+b <= width:
        q = width-a-b
        assert all(d >= 2*width+i for i, d in enumerate(singles[len(singles)-q:], 1))
    if b > width - a:
        events["columns"] += 1
        triples, pairs, dates = columns(width, a, b, events)
    else:
        events["marks"] += 1
        triples, pairs, dates = shift(width, ds[:a], b, singles, events, full_bound)
    assert (len(triples), len(pairs), len(dates)) == (a, b, len(singles))
    rows = triples + pairs + [(t,) for t in dates]
    audit(rows, ds[:n] + [3*width]*pad, [3]*a + [2]*b + [1]*len(singles))
    # After removing padding, collapse the gaps and keep zeroes for absent tasks.
    rank = {t: i for i, t in enumerate(sorted(t for row in rows[:n] for t in row), 1)}
    return [tuple(rank[t] for t in row) for row in rows[:n]] + [()]*(len(ds)-n)


def construct(ds, events):
    width = ds[0]
    assert sum(core(ds)[0]) <= 3*width
    rows = mixed(ds, width, events, True)
    tail = sorted((cap, i, j) for i, d in enumerate(ds)
                  for j, cap in enumerate((d, (3*d+1)//2, 2*d+1), 1)
                  if j > len(rows[i]))
    assert all(cap > 3*width and cap >= len(ds)*3-len(tail)+k
               for k, (cap, _, _) in enumerate(tail, 1))
    events["restored visits"] += len(tail)
    restore(ds, rows, tail, Counter())


def exhaustive(bound, events):
    tests = 0
    for n in range(1, bound+1):
        for tup in combinations_with_replacement(range(1, 3*n+1), n):
            if tup[0] > n:
                continue
            ds = list(tup)
            ok = all(sum(bisect_right(ds, v) for v in (u, 2*u//3, (u-1)//2)) <= u
                     for u in range(3*ds[0], 3*n))
            assert ok == (sum(core(ds)[0]) <= 3*ds[0])
            if ok:
                construct(ds, events)
                events["density above one"] += density(ds) > 1
                tests += 1
    return tests


def sampled(trials, events):
    rng = Random(140833)
    accept = 0
    while accept < trials:
        w = rng.randint(3, 48)
        a = rng.randint(1, w)
        b = rng.randint(0, 3*(w-a)//2)
        c = 3*(w-a) - 2*b
        ds = [w] + [rng.randint(w, (3*w-1)//2) for _ in range(a-1)]
        ds += [rng.randint((3*w+1)//2, 2*w) for _ in range(b)]
        if rng.randrange(2):
            ds += [2*w+1]*c
        else:
            ds += [rng.randint(2*w+1, 3*w) for _ in range(c)]
        ds.sort()
        if density(ds) > 1:
            continue
        mixed(ds, w, events)
        if sum(core(ds)[0]) <= 3*w:
            events["whole profiles"] += 1
            construct(ds, Counter())
        accept += 1


def examples(limit):
    events = Counter()
    mixed([30] + [34]*24 + [64]*15, 30, events)
    assert events["first after W"] == 1
    mixed([30] + [44]*19 + [61]*25 + [64] + [90]*4, 30, events)
    assert events["separated late dates"]
    for w in range(2, limit+1):
        ds = [w]*w + [2*w+1]
        assert sum(core(ds)[0]) == 3*w+1 and density(ds) > 1
        for a in range(1, w+1):
            p = w-a
            for b in range(3*p//2+1):
                c = 3*p-2*b
                # Exercise every layout with tight first limits for the pairs,
                # and arbitrary early singleton limits respecting the rank test.
                ds = [w]*a + [(3*w+1)//2]*b + [2*w+1]*c
                q = max(0, p-b)
                if q:
                    ds[-q:] = [2*w+i for i in range(1, q+1)]
                mixed(ds, w, events, True)
    print("examples and layouts", dict(events))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tasks", type=int, default=4)
    parser.add_argument("--width", type=int, default=10)
    parser.add_argument("--trials", type=int, default=50)
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    examples(args.width)
    events = Counter()
    count = exhaustive(args.tasks, events)
    print(f"{count} profiles through n={args.tasks}", dict(events), flush=True)
    events = Counter()
    sampled(args.trials, events)
    print(f"{args.trials} sampled profiles", dict(events))


if __name__ == "__main__":
    main()
