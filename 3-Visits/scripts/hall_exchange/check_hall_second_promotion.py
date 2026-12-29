#!/usr/bin/env python3
"""Replay monotone moves on round robins and test the two-donor hole argument."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


def legal(row, d):
    a, b, c = sorted(row)
    return 0 < a < b < c and max(a, b-a, c-b) <= d


class State:
    def __init__(self, n, phase, ds):
        self.n = n
        self.x = phase
        self.d = ds
        self.rows = {i: {i, i+n, i+2*n} for i in ds}
        self.h = phase+2*n
        self.rows[phase].remove(self.h)
        if phase == n:
            self.rows[n-1].remove(n-1)
            self.rows[n-1].add(n)
            self.rows[n].remove(n)
            self.rows[n].add(n-1)
        self.moves = 0
        self.strict = 0
        self.check()

    def check(self):
        seen = set() if self.h is None else {self.h}
        for i, row in self.rows.items():
            assert seen.isdisjoint(row)
            seen.update(row)
            if i == self.x:
                assert len(row) == 2
                assert any(legal(row | {t}, self.d[i])
                           for t in range(1, 3*self.n+1) if t not in row)
            else:
                assert len(row) == 3 and legal(row, self.d[i])
        assert seen == set(range(1, 3*self.n+1))

    def owner(self, t):
        return next(i for i, row in self.rows.items() if t in row)

    def move(self, t):
        i = self.owner(t)
        assert self.x != i
        self.rows[i].remove(t)
        self.rows[i].add(self.h)
        self.h = t
        self.moves += 1
        self.check()

    def swap(self, s, t):
        i, j = self.owner(s), self.owner(t)
        assert i != j and self.x not in (i, j)
        self.rows[i].remove(s)
        self.rows[j].remove(t)
        self.rows[i].add(t)
        self.rows[j].add(s)
        self.moves += 1
        self.check()

    def take(self, t):
        i = self.x
        if self.h == t:
            self.x = self.h = None
        else:
            j = self.owner(t)
            assert i != j and self.d[j] > self.d[i]
            self.rows[j].remove(t)
            self.strict += 1
            self.x = j
        self.rows[i].add(t)
        self.moves += 1
        self.check()


def repair(n, p, ds):
    s = State(n, p, ds)
    if min(ds[i] for i in ds if i != p) > n:
        if p <= n-2:
            s.move(2*n+p-1)
            s.take(p+1)
            s.move(p)
            s.take(p)
        else:
            if p == n:
                s.swap(n-2, n)
                s.move(3*n-1)
            s.move(3*n-2)
            s.move(3*n-3)
            s.take(2*n-2)
            s.move(n+p)
            s.take(n+p)
        assert s.x is None and s.strict == 1
        return 'finish', s.moves

    left, right = (p+1, n+p-1) if p < n else (n+1, 2*n-2)
    for t in range(left, right):
        i, j = s.owner(t), s.owner(t+1)
        if (ds[i] == n) != (ds[j] == n):
            u, v = (t, t+1) if ds[i] == n else (t+1, t)
            s.take(u)
            s.swap(u, v)
            s.take(u)
            assert s.strict == 2
            return 'adjacent', s.moves

    assert p == n
    if ds[n-1] > n:
        s.swap(n-2, n)
        kind = 'first swap'
    else:
        s.swap(3*n-2, 3*n-1)
        s.swap(2*n-2, 2*n-1)
        kind = 'last and middle swaps'
    s.take(2*n-2)
    s.take(2*n-1)
    assert s.strict == 2
    return kind, s.moves


def no_swap_trap(n):
    # Enumerate the entire forward component without full swaps. Use the
    # concrete triples to test all transports, transfers and completions.
    ds = {i: n for i in range(1, n+1)}
    ds[n], ds[n-1] = n-1, n+2
    assert sum(Fraction(1, d) for d in ds.values()) <= 1
    s = State(n, n, ds)
    todo = [(s.x, s.h, tuple(frozenset(row) for row in s.rows.values()))]
    seen = set()
    while todo:
        state = todo.pop()
        if state in seen:
            continue
        seen.add(state)
        x, h, rows = state
        assert not legal(rows[x-1] | {h}, ds[x])
        for j, row in enumerate(rows, 1):
            if j == x:
                continue
            for t in row:
                if legal((row-{t}) | {h}, ds[j]):
                    moved = list(rows)
                    moved[j-1] = (row-{t}) | {h}
                    todo.append((x, t, tuple(moved)))
                if ds[j] >= ds[x] and legal(rows[x-1] | {t}, ds[x]):
                    assert x == n and j < n-1
                    moved = list(rows)
                    moved[x-1] = rows[x-1] | {t}
                    moved[j-1] = row-{t}
                    todo.append((j, h, tuple(moved)))
    assert len(seen) == 2*(n-1)
    return len(seen)


def buffer_tests():
    # Enumerate the donor whose donated visit may need to change. The other
    # donor remains untouched until the two strict transfers.
    tests = Counter()
    for d in range(3, 12):
        for row in combinations(range(1, 3*d+1), 3):
            if not legal(row, d):
                continue
            for taken in row:
                for other in range(max(1, taken-d+1), taken+d):
                    if other in row:
                        continue
                    if other < taken:
                        holes = range(taken+1, other+d+1)
                        side = 'right'
                    else:
                        holes = range(max(1, other-d), taken)
                        side = 'left'
                    for h in holes:
                        if h in row:
                            continue
                        if legal((set(row)-{taken}) | {other}, d):
                            tests[side, 'direct'] += 1
                            continue
                        after = (set(row)-{row[-1]}) | {h}
                        assert legal(after, d)
                        if taken == row[-1]:
                            assert h < taken
                            tests['finish'] += 1
                            continue
                        assert legal((after-{taken}) | {other}, d)
                        tests[side, 'prepared'] += 1
    print('hole criterion', dict(tests))


def critical_tests():
    # Random full states at the sorted deadline boundary, using m=1..5.
    # Keep a designated set of nonminimum dates in the extension window.
    rng = Random(571)
    counts = Counter()
    for _ in range(20000):
        a = rng.randint(6, 21)
        m = rng.randint(1, min(a-5, 5))
        n = rng.randint(a+1, a+8)
        D = n+2*m-1
        kind = rng.choice(['legal', 'late', 'gap', 'exceptional'])
        x = rng.randint(1, a)
        if kind == 'legal':
            y = x+rng.randint(1, a)
            lo, hi = y+1, y+a
        elif kind == 'late':
            x, y = a+1, a+1+rng.randint(1, a)
            lo, hi = 1, a
        elif kind == 'gap':
            y = x+a+1
            lo, hi = x+1, x+a
        else:
            x, y = rng.randint(a-m+1, a), 2*a+2
            lo, hi = a+2, x+a
        h = y+(a+1 if kind == 'legal' else rng.randint(1, a+1))
        free = set(range(1, 3*n+1)) - {x, y, h}
        # Treat the 3(m-1) other frozen dates as arbitrary obstructions.
        fixed = set(rng.sample(sorted(free), 3*(m-1)))
        free -= fixed
        days = sorted(free)
        rng.shuffle(days)
        rows = [set(days[i:i+3]) for i in range(0, len(days), 3)]
        ds = [max(D, need(row)) for row in rows]
        if min(ds) != D:
            continue
        cutoff = (1 if kind == 'late' else lo-1 if kind == 'legal' else x)
        while h > cutoff+D:
            valid = [(i, t) for i, row in enumerate(rows) for t in row
                     if h-D <= t < h and legal((row-{t}) | {h}, ds[i])]
            if not valid:
                assert kind == 'late'
                assert all(any(h-D <= t < h for t in row) for row in rows)
                break
            i, t = rng.choice(valid)
            rows[i] = (rows[i]-{t}) | {h}
            h = t
            counts['slides'] += 1
            if lo <= h <= hi:
                break
        counts[kind] += 1
        if lo <= h <= hi:
            continue
        for i, row in enumerate(rows):
            within = sorted(t for t in row if lo <= t <= hi)
            if len(within) > 1:
                if h > cutoff+D:
                    assert kind == 'late' and legal((row-{within[0]}) | {h}, ds[i])
                    counts['release via first'] += 1
                else:
                    assert any(legal((row-{t}) | {h}, ds[i]) for t in within)
                    counts['release via duplicate'] += 1
        if kind != 'late':
            assert max(hi, h) - min(lo, h) <= D
    print('boundary windows', dict(counts))


def need(row):
    x, y, z = sorted(row)
    return max(x, y-x, z-y)


def run():
    buffer_tests()
    critical_tests()
    counts = Counter()
    for n in range(7, 13):
        for p in range(1, n+1):
            for other in product((n, n+1), repeat=n-1):
                if max(other) == n:
                    continue
                ds = dict(enumerate(other[:p-1] + (n-1,) + other[p-1:], 1))
                counts[repair(n, p, ds)] += 1
    print('round robins', dict(counts), 'total', sum(counts.values()))
    print('closed states without swaps', sum(no_swap_trap(n) for n in range(7, 61)))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    run()
