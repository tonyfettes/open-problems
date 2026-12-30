#!/usr/bin/env python3
"""Construct and independently replay a repair at m=1, D=n+1, max d_i>D."""
from collections import Counter
from fractions import Fraction
from random import Random

from check_hall_equal_donors import Calendar, need


def order_tail(slots, owner, exchange, stats):
    """Only swap in these 2b slots. Physical dates may skip one position."""
    b = len(slots)//2
    rank = {v: j for j, v in enumerate(slots)}

    def pairs():
        out = {}
        for v in slots:
            out.setdefault(owner(v), []).append(v)
        return list(out.values())  # order of first encounter

    # First make every last gap at most b in occupied ranks.
    while True:
        t = next((t for s, t in pairs() if rank[t]-rank[s] > b), None)
        if t is None:
            break
        seen = set()
        for v in slots[rank[t]-b:rank[t]]:
            if owner(v) in seen:
                exchange(v, t)
                stats['shorten'] += 1
                break
            seen.add(owner(v))
        else:
            raise AssertionError('missing repeated row')

    # Match the order of thirds to that of seconds.
    while True:
        p = pairs()
        inv = next(((t, u) for (_, t), (_, u) in zip(p, p[1:]) if t > u), None)
        if inv is None:
            break
        exchange(*inv)

    # Separate both rounds by crossing adjacent third/second inversions.
    while True:
        lasts = {t for s, t in pairs()}
        inv = next(((u, v) for u, v in zip(slots, slots[1:])
                    if u in lasts and v not in lasts), None)
        if inv is None:
            break
        exchange(*inv)
    assert pairs() == [list(pair) for pair in zip(slots[:b], slots[b:])]


class Repair(Calendar):
    def __init__(self, a, rows, ds, stats):
        super().__init__(a, 1, rows, stats, ds)
        self.T = 3*self.n
        self.x0, self.y = sorted(self.rows[0])
        assert self.x == 0 and self.a < self.n and self.a >= 6
        assert min(ds[1:]) == self.D and max(ds) > self.D
        assert self.x0 > 1

    def overfull(self):
        return next((i for i in self.high if sorted(self.rows[i])[1] <= self.D), None)

    def pull(self):
        # A prefix duplicate exists. Return the hole to the prefix.
        D = self.D
        while self.h > D:
            p = self.h-D
            for i in self.high:
                window = [v for v in self.rows[i] if p <= v < self.h]
                if len(window) >= 2:
                    self.exchange(max(window), self.h)
                    self.stats['repeat'] += 1
                    break
            else:
                i = self.overfull()
                assert i is not None and min(self.rows[i]) < p
                self.stats['drop first'] += 1
                self.exchange(min(self.rows[i]), self.h)
        assert self.h <= D

    def assign(self, desired, hole=None):
        # Fill the strongest lower bounds first. This order can differ from
        # the order of the second dates when deadlines vary.
        D = self.D
        current = {i: min(self.rows[i]) for i in self.high}
        if hole is not None:
            current[-1], desired[-1] = self.h, hole
        assert set(current.values()) == set(desired.values())
        for i in sorted(self.high, key=lambda j: sorted(self.rows[j])[1]-self.ds[j],
                        reverse=True):
            u, v = current[i], desired[i]
            if u != v:
                j = next(j for j in current if current[j] == v)
                self.exchange(u, v)
                current[i], current[j] = v, u
        assert current == desired and max(current.values()) <= D

    def align(self):
        slots = [v for v in range(self.D+1, self.T+1) if v not in (self.h, self.y)]
        assert len(slots) == 2*self.b
        order_tail(slots, self.owner, self.exchange, self.stats)
        order = self.ordered()
        dates = sorted(min(self.rows[i]) for i in order)
        self.assign(dict(zip(order, dates)), self.h if self.h <= self.D else None)
        return order

    def promote_helper(self, order):
        # Move one row with slack to the first position. No defect transfer.
        j = next(j for j, i in enumerate(order) if self.ds[i] > self.D)
        while j:
            i, k = order[j-1:j+1]
            left, right = sorted(self.rows[i]), sorted(self.rows[k])
            assert right[1] == left[1]+1
            for u, v in zip(left, right):
                self.exchange(u, v)
            order[j-1], order[j] = k, i
            self.stats['pass'] += 1
            j -= 1

    def solve(self):
        x, y, D, a = self.x0, self.y, self.D, self.a
        if y <= D:
            if self.h > D and self.overfull() is not None:
                self.pull()
            if self.h > D:
                self.stats['A aligned'] += 1
                self.exchange(self.T, self.h)
                order = self.align()
                self.promote_helper(order)
            self.exchange(1, self.h)
            if self.fits(1):
                self.take(1)
            else:
                self.take(y-a)
                self.exchange(y, 1)
                self.take(y)
            return

        if self.h > D:
            self.pull()
        while True:
            missing = [i for i in self.high if min(self.rows[i]) > D]
            if not missing:
                break
            self.stats['insert missing'] += 1
            self.exchange(max(self.rows[missing[0]]), self.h)
            self.pull()
            assert sum(min(self.rows[i]) > D for i in self.high) == len(missing)-1
        self.exchange(1, self.h)
        if self.fits(1):
            self.take(1)
            return
        order = self.align()
        exceptional = y == 2*a+2
        u, z = y-a, 2 if exceptional else 1
        if exceptional and y == D+1:
            self.stats['exceptional helper'] += 1
            self.promote_helper(order)
        future = sorted(set(range(1, D+1)) - {z, u})
        self.assign({i: u if f == x else f for i, f in zip(order, future)}, z)
        self.take(u)
        self.exchange(x, z)
        self.take(x)


def verify(rows, ds, trace):
    """Replay the emitted moves in a chronological word with no row-set operations."""
    T = 3*len(rows)
    word = [None]*(T+1)
    for i, row in enumerate(rows):
        for t in row:
            assert 1 <= t <= T and word[t] is None
            word[t] = i
    assert word[1:].count(None) == 1
    deficit = 0
    for kind, u, *rest in trace:
        assert deficit is not None
        if kind in ('hole', 'swap'):
            v, = rest
            assert word[u] not in (None, deficit) and word[v] not in (word[u], deficit)
            assert (kind == 'hole') == (word[v] is None)
            word[u], word[v] = word[v], word[u]
        else:
            assert not rest and kind in ('raise', 'finish')
            assert (kind == 'finish') == (word[u] is None)
            assert word[u] is None or ds[word[u]] > ds[deficit]
            word[u], deficit = deficit, word[u]
        counts = [0]*len(rows)
        last = [0]*len(rows)
        for v, i in enumerate(word[1:], 1):
            if i is None:
                continue
            if i != deficit:
                assert v-last[i] <= ds[i]
            counts[i] += 1
            last[i] = v
        assert all(c == 3-(i == deficit) for i, c in enumerate(counts))
    assert deficit is None and sum(m[0] == 'raise' for m in trace) <= 1


def run_case(a, rows, ds, stats):
    c = Repair(a, rows, ds, stats)
    c.solve()
    assert c.h is c.x is None
    verify(rows, ds, c.trace)
    stats['cases'] += 1


def matchings(slots):
    if not slots:
        yield []
        return
    for j in range(1, len(slots)):
        for pairs in matchings(slots[1:j]+slots[j+1:]):
            yield [(slots[0], slots[j])] + pairs


def tail_test():
    stats = Counter()
    for omitted in range(1, 14):
        slots = [v for v in range(1, 14) if v != omitted]
        for pairs in matchings(slots):
            labels = {v: i for i, pair in enumerate(pairs) for v in pair}
            # Tighten each independent bound as far as the input permits.
            deadline = [max(8, t-s) for s, t in pairs]
            initial = [s for s, t in pairs]

            def exchange(u, v):
                i, j = labels[u], labels[v]
                assert i != j
                labels[u], labels[v] = j, i
                for k in (i, j):
                    s, t = [d for d in slots if labels[d] == k]
                    assert s <= initial[k] and t-s <= deadline[k]
                stats['swaps'] += 1

            order_tail(slots, labels.get, exchange, stats)
            assert [labels[v] for v in slots] == list(range(6))*2
            stats['matchings'] += 1
    print('tail', dict(stats), flush=True)


def sharp():
    stats = Counter()
    for a in range(6, 61):
        D, n, b = a+3, a+2, a+1
        ds = [a, D+1]+[D]*(b-1)
        assert sum(Fraction(1, d) for d in ds) < 1
        X = {2, D}
        assert need(X | {D+2}) == a+1
        firsts = [1]+list(range(3, D))
        tail = [D+1]+list(range(D+3, 3*n+1))
        rows = [X]+[{f, tail[i], tail[b+i]} for i, f in enumerate(firsts)]
        extensions = {v for v in range(1, 3*n+1) if v not in X and need(X | {v}) <= a}
        assert extensions == set(range(3, D))
        assert not extensions.intersection(rows[1])
        run_case(a, rows, ds, stats)
    assert stats['raise'] == stats['cases']
    print('sharp', dict(stats), flush=True)


def examples():
    # The unique larger row starts at the last phase. The exceptional pair
    # needs the hole at 2, and the first second date equals D+2.
    stats = Counter()
    for a in range(6, 17):
        for D in (2*a+1, 2*a+2):
            b = D-2
            y = 2*a+2
            hole = 1 if y > D else 3*(D-1)
            dates = sorted(set(range(1, 3*(D-1)+1)) - {a, y, hole})
            rows = [{a, y}]+[set(dates[i::b]) for i in range(b)]
            ds = [a]+[D]*(b-1)+[D+1]
            run_case(a, rows, ds, stats)
    assert stats['exceptional helper'] == stats['A aligned'] == 11
    print('endpoint stress (density unrestricted)', dict(stats), flush=True)


def generated():
    rng = Random(723031)
    groups = [Counter(), Counter()]
    for attempt in range(12000):
        actual = attempt % 2
        a = rng.randint(6, 16)
        D = rng.randint(a+2, 2*a+3)
        b, T = D-2, 3*(D-1)
        x = rng.randint(2, a)
        case = rng.randrange(4)
        if case == 0:
            y = x+rng.randint(1, a)
        elif case == 1:
            y = x+a+1
        elif case == 2:
            x, y = a+1, a+1+rng.randint(1, a)
        else:
            x, y = a+1 if actual else a, 2*a+2
        if actual:
            hole = y+(a+1 if case == 0 else rng.randint(1, a+1))
            assert need([x, y, hole]) == a+1
        else:
            hole = rng.choice(sorted(set(range(1, T+1)) - {x, y}))
        dates = sorted(set(range(1, T+1)) - {x, y, hole})
        if rng.randrange(3):
            for _ in range(rng.randrange(2*b)):
                i, j = rng.sample(range(len(dates)), 2)
                dates[i], dates[j] = dates[j], dates[i]
        rows = [{x, y}]+[set(dates[i::b]) for i in range(b)]
        ds = [a]+[max(D, need(row)) for row in rows[1:]]
        if min(ds[1:]) > D:
            continue
        if max(ds) == D:
            ds[-1] += 1
        if sum(Fraction(1, d) for d in ds) > 1:
            continue
        if case == 3 and actual:
            i = next(i for i, row in enumerate(rows) if a in row)
            rows[0] ^= {a, a+1}
            rows[i] ^= {a, a+1}
        stats = groups[actual]
        stats[['legal', 'gap', 'late', 'exceptional'][case]] += 1
        run_case(a, rows, ds, stats)
    for title, stats in zip(('partial', 'tightening'), groups):
        print(title, dict(stats), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    sharp()
    examples()
    generated()
    tail_test()
