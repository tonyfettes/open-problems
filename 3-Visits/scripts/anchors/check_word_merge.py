#!/usr/bin/env python3
"""Exact interleaving of two prescribed visit orders by monotone implications."""

import argparse
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_second_visit_exchange import audit, core, restore


def valid(word, limits):
    last = {}
    for pos, label in enumerate(word, 1):
        if pos - last.get(label, 0) > limits[label]:
            return False
        last[label] = pos
    return True


def merge(p, q, limits):
    """Return the legal merge with componentwise earliest P dates, or None.

    The two words have disjoint label sets and limits is indexed by their labels.
    An implication (i,j) means that at least j Q letters precede P position i+1.
    """
    assert set(p).isdisjoint(q)
    if not valid(p, limits) or not valid(q, limits):
        return None
    n = len(p)
    upper = [len(q)]*n
    back = [None]*n
    last = {}
    for i, label in enumerate(p):
        d = limits[label]
        if label in last:
            k = last[label]
            back[i] = (k, d-i+k)
        else:
            upper[i] = d-i-1
        last[label] = i

    pending = deque()
    forward = [None]*(len(q)+1)
    last = {}
    for j, label in enumerate(q, 1):
        d = limits[label]
        if label in last:
            k = last[label]
            forward[k] = (j, d-j+k)
        else:
            pending.append((d-j, j))
        last[label] = j

    lower = [0]*n
    while pending:
        i, j = pending.popleft()
        if i >= n or j <= lower[i]:
            continue
        if j > upper[i]:
            return None
        old, lower[i] = lower[i], j
        pending.append((i+1, j))
        if back[i]:
            k, room = back[i]
            pending.append((k, j-room))
        # Apply the Q return implication once at every newly reached level.
        for s in range(old+1, j+1):
            if forward[s]:
                t, room = forward[s]
                pending.append((i+room, t))

    j = 0
    out = []
    for label, end in zip(p, lower, strict=True):
        out.extend(q[j:end])
        out.append(label)
        j = end
    out.extend(q[j:])
    assert valid(out, limits)
    return tuple(out)


def brute(p, q, limits):
    # The first valid tuple of P positions in lexicographic order must agree
    # with the componentwise minimum if the claimed least merge exists.
    for slots in combinations(range(len(p)+len(q)), len(p)):
        chosen, x, y = set(slots), iter(p), iter(q)
        word = tuple(next(x) if i in chosen else next(y) for i in range(len(p)+len(q)))
        if valid(word, limits):
            return word
    return None


def checks(trials):
    events = Counter()
    for x in product((0, 1), repeat=3):
        for y in product((2, 3), repeat=3):
            if len(set(x+y)) < 4:
                continue
            for ds in product(range(1, 7), repeat=4):
                result = merge(x, y, ds)
                assert result == brute(x, y, ds)
                events["box"] += 1
                if result is not None:
                    events["box feasible"] += 1
    rng = Random(2031)
    for _ in range(trials):
        rows = []
        for i in range(rng.randint(2, 4)):
            rows.append([i]*rng.randint(1, 3))
        split = rng.randrange(1, len(rows))
        x, y = sum(rows[:split], []), sum(rows[split:], [])
        rng.shuffle(x)
        rng.shuffle(y)
        ds = [rng.randint(1, len(x+y)) for _ in rows]
        assert merge(x, y, ds) == brute(x, y, ds)
        events["random"] += 1
    return events


def family(limit, stride):
    events = Counter()
    for r in range(3, limit+1):
        w, x, h, a, b = 4*r, 2*r, r, 3*r, 2*r+1
        for extra in (0, 1):
            if extra and r < 5:
                continue
            ds = [w]*x+[w+1]*h+[2*w+2]*(b-1)+[2*w+2+extra]
            assert sum(Fraction(1, d) for d in ds) <= 1
            counts, tail = core(ds)
            assert counts == [3]*a+[2]*b
            left, right = tuple(range(a)), tuple(range(a, a+b))
            for first in (left, left[::-1]):
                for second in (right, right[::-1]):
                    assert merge(first*3, second*2, ds) is None
                    events["cyclic failures"] += 1
                    word = merge(first*3, second[:1]*2+second[1:]*2, ds)
                    assert word is not None
                    events["fixed"] += 1

            rows = [(i, i+w, i+2*w) for i in range(3, a+3)]
            rows += [(1, 2)]
            rows += [(a+2+i, 2*w+a+2+i) for i in range(1, r+1)]
            rows += [(w+a+2+i, 2*w+a+2+r+i) for i in range(1, r+1)]
            audit(rows, ds, counts)
            if events["explicit"] % stride == 0:
                restore(ds, rows, tail, Counter())
                events["restored"] += 1
            events["explicit"] += 1
    return events


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=28)
    parser.add_argument("--stride", type=int, default=10)
    parser.add_argument("--trials", type=int, default=1000)
    args = parser.parse_args()
    print("brute comparisons", dict(sorted(checks(args.trials).items())), flush=True)
    print("family", dict(sorted(family(args.limit, args.stride).items())))


if __name__ == "__main__":
    main()
