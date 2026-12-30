#!/usr/bin/env python3
"""Two short rows at D=n+2. Check complete traces, including defect transfers."""
from collections import Counter
from fractions import Fraction
from random import Random

from check_hall_equal_donors import Calendar, need
from check_hall_one_short import order_tail
from check_hall_penultimate import Layer, verify_word


class Skip(Layer):
    def shift(self, t):
        """Section 6 of hall_penultimate, skipping the two deficient dates."""
        self.sort_early()
        assert self.x == self.order[self.K-1]
        assert all(self.owner(v) in self.low for v in (1,2,3))
        self.skip(self.tail, t)

    def skip(self, tail, t):
        frozen = self.rows[self.x].copy()
        for v in reversed(tail[:-1]):
            if v not in frozen:
                self.exchange(v, self.h)
        assert self.h == tail[0]
        self.exchange(t, self.h)
        self.take(t)
        assert sum(step[0] == 'equal' for step in self.trace) <= 1


class TwoShort(Skip):
    def __init__(self, a, rows, ds, stats):
        Calendar.__init__(self, a, 2, rows, stats, ds)
        self.D = self.n+2
        self.T = 3*self.n
        assert self.x == 0 and 7 <= a < self.n and ds[:2] == [a, a]
        assert min(ds[2:]) == self.D and sum(Fraction(1, d) for d in ds) <= 1
        x, y = sorted(rows[0])
        assert ((x <= a and y-x <= a+1) or (x == a+1 and y <= 2*a+1)
                or (x in (a-1, a) and y == 2*a+2))

    def reduce(self):
        # Run while a duplicate prevents normalization. An absent row M
        # wholly to the left can supply its *second*, keeping its last.
        D = self.D
        while True:
            t = max(self.rows[1])
            if t <= D:
                return
            if self.h <= D:
                self.exchange(t, self.h)
                continue
            if not self.dup():
                assert len(self.late()) == 1
                return
            if self.left():
                continue
            i, = self.dup()
            f, s, v = sorted(self.rows[i])
            p = self.h-D
            assert s < p and D < t < self.h
            if v > self.h:
                self.stats['straddling'] += 1
                self.exchange(f, self.h)
            elif v >= t-D:
                self.stats['keep third'] += 1
                self.exchange(s, t)
            else:
                self.stats['successor'] += 1
                for k in range(t-D, p):
                    q = min(u for u in self.rows[self.owner(k)] if u > k)
                    if q < t:
                        self.exchange(q, t)
                        break
                else:
                    raise AssertionError('no successor')

    def canonical(self):
        D = self.D
        self.exchange(self.T, self.h)
        late, = self.late()
        assert not self.dup() and self.h == self.T
        tail = [v for v in range(D+1, self.T) if v != late]
        order_tail(tail, self.owner, self.exchange, self.stats)
        self.order = [self.owner(v) for v in tail[:self.b]]
        self.work = self.order[:]
        self.helper = max(self.high, key=self.ds.__getitem__)
        if self.ds[self.helper] == D:
            self.helper = None

    def promote(self):
        # Take a first visit away from the helper and index 1.
        if self.A == 0:
            # Pinning has already made days 1,2,3 short.
            self.sort_early()
            if self.helper is not None:
                j = self.order.index(self.helper)
                while j:
                    l, r = self.order[j-1:j+1]
                    for u, v in zip(sorted(self.rows[l]), sorted(self.rows[r])):
                        self.exchange(u, v)
                    self.order[j-1], self.order[j] = r, l
                    j -= 1
            self.work = self.order[:]
        choices = [v for v in range(1, self.D+1)
                   if self.owner(v) in self.high and self.fits(v)]
        avoid = {self.order[0], self.helper}
        if self.helper is None and max(self.rows[self.A]) > self.D+self.b:
            avoid.add(self.order[-1])
        u = next(v for v in choices if self.owner(v) not in avoid)
        self.take(u)
        self.work = [i for i in self.order if i != self.x]
        # Compress R with A fixed. For the last step sort the first five days.
        early = set([u for u in range(1, 6) if u not in self.rows[self.A]][:3])
        while self.rows[self.R] != early:
            self.exchange(max(self.rows[self.R]), min(early-self.rows[self.R]))
        while self.rows[self.R] != {1, 2, 3}:
            self.exchange(max(self.rows[self.R]), min({1,2,3}-self.rows[self.R]))
        self.sort_early()

    def mixed_finish(self):
        H, D, A, a = self.helper, self.D, self.A, self.a
        # The unfilled row stays in place. Jump over it if necessary.
        j = self.work.index(H)
        while j:
            l, r = self.work[j-1:j+1]
            if self.order.index(r)-self.order.index(l) == 2:
                self.stats['jump'] += 1
            for u, v in zip(sorted(self.rows[l]), sorted(self.rows[r])):
                self.exchange(u, v)
            self.work[j-1], self.work[j] = r, l
            j -= 1
        assert H == self.work[0]
        f, s, t = sorted(self.rows[A])
        if sorted(self.rows[H])[1] > self.ds[H]:
            self.stats['first blocked'] += 1
            assert t == D+1 and self.ds[H] == D+1 and t < 3*a
            if t-s == a:
                if s-f == a:
                    self.stats['delay first'] += 1
                    self.simulated(f, f+1)
                self.simulated(s, s+1)
            self.exchange(D+1, D+2)
        # Assign the donor's future first to the helper for one step.
        dates = sorted(min(self.rows[i]) for i in self.work)
        first = dates.pop(self.order.index(self.x)-1)
        self.rematch([first]+dates)
        self.exchange(first, self.T)
        self.take(first)

    def common_finish(self):
        a, b, D, A, R = self.a, self.b, self.D, self.A, self.R
        assert D <= 2*a
        last = self.order[-1]
        if max(self.rows[A]) > D+b:
            self.stats['realign'] += 1
            assert last != self.x and max(self.rows[A]) == D+b+1
            self.exchange(D+b, D+b+1)
        if last != self.x:
            self.take(min(self.rows[last]))
        self.work = self.order[:-1]
        self.sort_early()
        # The remaining late short visit precedes both frozen dates.
        assert self.rows[last] == {D+b+1, D+2*b+1}
        for v in range(max(self.rows[A])-1, D, -1):
            self.exchange(v+1, v)
        # Prepare the short triples using only first visits as vacancies.
        f, s, t = sorted(self.rows[A])
        assert 4 <= f <= a and t == D+1
        if s != a+1:
            self.simulated(s, a+1)
        self.exchange(f, 1)
        r = a if D == a+3 else a+2
        if f != r:
            self.simulated(f, r)
        self.simulated(3, D)
        assert self.rows[A] == {1,a+1,D+1} and self.rows[R] == {2,r,D}
        self.sort_early()
        assert min(self.rows[self.work[-1]]) >= b+2
        self.skip(range(D+2, self.T+1), D)

    def solve(self):
        self.reduce()
        if max(self.rows[1]) <= self.D:
            if max(self.rows[0]) <= self.D:
                self.stats['prefix'] += 1
                super().solve()
                return
            self.pin()
            self.normalize()
            self.A, self.R = 0, 1
        else:
            self.A, self.R = 1, 0
        self.canonical()
        self.promote()
        if self.helper is None:
            self.stats['common'] += 1
            self.common_finish()
        else:
            self.stats['mixed'] += 1
            self.mixed_finish()


def replay(a, rows, ds, stats):
    c = TwoShort(a, rows, ds, stats)
    try:
        c.solve()
        assert c.x is c.h is None
        verify_word(rows, ds, c.trace)
        eq = sum(step[0] == 'equal' for step in c.trace)
        strict = sum(step[0] == 'raise' for step in c.trace)
        assert strict <= 1 and eq <= 1
        stats['equal='+str(eq)] += 1
        stats['cases'] += 1
    except Exception:
        print('failed', a, rows, ds, c.trace[-10:], c.rows, c.h, c.x, flush=True)
        raise


def samples(actual=False, trials=5000):
    rng = Random(367099+actual)
    stats = Counter()
    for _ in range(trials):
        a = rng.randint(7, 18)
        n = rng.randint(a+1, 2*a+2)
        b, D, T = n-2, n+2, 3*n
        x = rng.randint(1, a)
        style = rng.randrange(4)
        if style == 0:
            y = x+rng.randint(1, a)
        elif style == 1:
            y = x+a+1
        elif style == 2:
            x, y = a+1, rng.randint(a+2, 2*a+1)
        else:
            x, y = (a+1 if actual else rng.randint(a-1, a)), 2*a+2
        if actual:
            h = y+(a+1 if style == 0 else rng.randint(1, a+1))
            assert need([x,y,h]) == a+1 and h <= T
        else:
            h = rng.choice(sorted(set(range(1, T+1))-{x,y}))
        Y = [0]
        for i in range(3):
            Y.append(rng.choice(sorted(set(range(Y[-1]+1, Y[-1]+a+1))-{x,y,h})))
        rows = [{x,y}, set(Y[1:])]
        free = sorted(set(range(1,T+1)).difference(*rows, {h}))
        if rng.randrange(5) == 0:
            rng.shuffle(free)
        rows.extend(set(free[j::b]) for j in range(b))
        ds = [a,a]+[max(D, need(row)) for row in rows[2:]]
        if rng.randrange(3) == 0:
            ds[-1] = max(ds[-1], D+rng.randint(1,5))
        if min(ds[2:]) != D or sum(Fraction(1,d) for d in ds) > 1:
            continue
        if actual and style == 3:
            t = max(set(range(1,a+1))-{min(rows[1])})
            j = next(i for i,row in enumerate(rows) if t in row)
            rows[0] ^= {x,t}
            rows[j] ^= {x,t}
        replay(a, rows, ds, stats)
    print('tightenings' if actual else 'arbitrary holes', dict(stats), flush=True)


def targeted():
    stats = Counter()
    # In order, straddling, retaining the last, and counting successors.
    for a, D, h, rows in [
            (12,15,18,[{5,16},{3,7,17},{1,2,19}]),
            (12,15,19,[{5,18},{4,16,17},{1,2,3}]),
            (14,17,22,[{5,20},{6,18,21},{1,2,3},{4,19,35}]),
            (12,27,75,[{1,2},{4,16,28}]),
            (9,12,30,[{1,2},{9,12,21}]),
            (7,10,24,[{6,16},{1,2,3}])]:
        T = 3*(D-2)
        free = sorted(set(range(1,T+1)).difference(*rows,{h}))
        q = len(free)//3
        rows.extend(set(free[j::q]) for j in range(q))
        ds = [a,a]+[max(D,need(row)) for row in rows[2:]]
        if D == 27:
            # Give every helper deadline D+1.
            ds[3:] = [D+1]*(len(ds)-3)
        replay(a, rows, ds, stats)
    print('targeted', dict(stats), flush=True)
    for key in ('straddling','keep third','successor','first blocked','delay first','realign'):
        assert stats[key], key


def small():
    """All short configurations with one late visit at a=7, D=10, hole T.

    For each, use sorted long firsts and two rounds in the same order.
    Try all-D deadlines and the pointwise least deadlines >= D with the
    last row required to have at least D+1. Keep only admissible inputs.
    """
    from itertools import combinations
    a, D, b, T = 7, 10, 6, 24
    stats = Counter()
    days = set(range(1,T))
    triples = [set(r) for r in combinations(range(1,3*a+1), 3)
               if r[1] <= D and need(r) <= a]
    for x, y in combinations(range(1,2*a+3), 2):
        if not ((x <= a and y-x <= a+1) or (x == a+1 and y <= 2*a+1)
                or (x in (a-1, a) and y == 2*a+2)):
            continue
        for Y in triples:
            if x in Y or y in Y or (y > D) == (max(Y) > D):
                continue
            free = sorted(days - {x,y} - Y)
            rows = [{x,y}, Y]+[set(free[i::b]) for i in range(b)]
            ds = [a,a]+[max(D, need(r)) for r in rows[2:]]
            if max(ds) == D:
                replay(a, rows, ds, stats)
            ds[-1] = max(D+1, ds[-1])
            if min(ds[2:]) == D:
                replay(a, rows, ds, stats)
    print('small ordered tails', dict(stats), flush=True)


def regression():
    """Re-run the earlier input families with only the last shift replaced."""
    from unittest.mock import patch
    import check_hall_penultimate as original
    with patch.object(original, 'Layer', Skip):
        original.targeted()
        original.samples()
        original.samples(actual=True)
        original.samples(1500, two=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    targeted()
    small()
    samples()
    samples(actual=True)
    regression()
