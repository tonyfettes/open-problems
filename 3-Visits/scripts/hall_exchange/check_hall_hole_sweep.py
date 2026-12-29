#!/usr/bin/env python3
"""Replay actual hole transports on complete ordered slot sets and all triples."""
from collections import Counter
from itertools import combinations, product
from random import Random


def need(row):
    a, b, c = sorted(row)
    return max(a, b-a, c-b)


def verify(slots, rows, counts, rng=None):
    # All mutable dates are represented by ranks. Legality uses physical days.
    b = len(rows)
    n = 3*b+1
    assert len(slots) == n+1 and slots[0] == 0
    width = max(slots[j+b+1]-slots[j] for j in range(n-b))
    ds = [max(width, need(slots[x] for x in row)) for row in rows]
    if rng is not None:
        ds = [d + rng.randint(0, 4) for d in ds]
    owner = [-1]*(n+1)
    for i, row in enumerate(rows):
        for u in row:
            assert owner[u] == -1
            owner[u] = i
    h = owner.index(-1, 1)
    assert owner.count(-1) == 2
    rows = [set(row) for row in rows]

    def allows(u):
        i = owner[u]
        return need(slots[x] for x in (rows[i] - {u}) | {h}) <= ds[i]

    def transport(u):
        nonlocal h
        i = owner[u]
        assert 1 <= u <= n and i >= 0 and owner[h] == -1 and allows(u)
        rows[i].remove(u)
        rows[i].add(h)
        owner[u], owner[h] = -1, i
        h = u
        counts['moves'] += 1

    def backward(floor):
        seen = {}
        for u in range(h-1, max(floor, h-b-2), -1):
            i = owner[u]
            if i in seen:
                transport(seen[i])
                return
            seen[i] = u
        raise AssertionError((h, floor, rows))

    while h > 1:
        if h <= b+1:
            transport(h-1)
        else:
            backward(0)
    for t in range(2, n+1):
        assert h == t-1
        if not allows(t):
            i = owner[t]
            q = min(u for u in rows[i] if u > t)
            assert q > t+b
            counts['detours'] += 1
            transport(max(rows[i]))
            while h > t+b:
                backward(t)
            assert t < h <= t+b and owner[t] == i
        transport(t)
        assert h == t
    counts['starts'] += 1


def partitions(days):
    if not days:
        yield ()
        return
    first = min(days)
    for a, b in combinations(sorted(days-{first}), 2):
        for rest in partitions(days-{first, a, b}):
            yield ((first, a, b), *rest)


def run():
    for b in range(1, 5):
        n = 3*b+1
        stats = Counter()
        for hole in range(1, n+1):
            for rows in partitions(set(range(1, n+1)) - {hole}):
                verify(list(range(n+1)), rows, stats)
        print('unit', b, dict(stats), flush=True)
    rng = Random(739)
    stats = Counter()
    for _ in range(5000):
        b = rng.randint(2, 18)
        slots = [0]
        for _ in range(3*b+1):
            slots.append(slots[-1] + rng.randint(1, 6))
        order = list(range(1, 3*b+2))
        rng.shuffle(order)
        verify(slots, [order[j:j+3] for j in range(0, 3*b, 3)], stats, rng)
    print('nonuniform', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    run()
