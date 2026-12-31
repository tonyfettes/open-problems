#!/usr/bin/env python3
"""Construct and independently replay fixed-calendar induction for arbitrary delta."""
from collections import Counter
from fractions import Fraction
from random import Random

from check_hall_equal_donors import Calendar, need
from check_hall_one_short import order_tail
from check_hall_penultimate import Layer, verify_word


class Induction(Layer):
    def __init__(self, a, m, rows, ds, stats):
        Calendar.__init__(self, a, m, rows, stats, ds)
        self.D, self.T = min(ds[m:]), 3*self.n
        self.k = k = self.n+2*m-self.D
        self.P = k+1
        assert k >= 2 and 3*(m-k) >= k+1
        assert a-m >= 2*k+3 and a < self.n and ds[:m] == [a]*m
        assert self.x == 0 and sum(Fraction(1,d) for d in ds) <= 1
        x, y = sorted(rows[0])
        assert ((x <= a and y-x <= a+1) or (x == a+1 and y <= 2*a+1)
                or (a-m+1 <= x <= a and y == 2*a+2))
        stats['pair '+('exceptional' if y == 2*a+2 else 'late' if x > a
                       else 'gap' if y-x > a else 'legal')] += 1

    def reserve(self, limit):
        for u in range(1, limit+1):
            if self.owner(u) not in self.low:
                v = max(max(self.rows[i]) for i in range(1, self.m)
                        if max(self.rows[i]) <= self.D)
                assert v > u
                self.exchange(v, u)

    def reduce(self):
        D, k = self.D, self.k
        while True:
            lasts = sorted(max(self.rows[i]) for i in range(1, self.m)
                           if max(self.rows[i]) > D)
            if len(lasts) < k:
                break
            if self.h < lasts[-1]:
                self.exchange(lasts[-1], self.h)
                continue
            if self.left():
                continue
            h, p, t = self.h, self.h-D, lasts[0]
            assert p <= self.a and self.dup()
            for i in self.dup():
                f, s, v = sorted(self.rows[i])
                assert s < p
                if v > h:
                    self.stats['straddle'] += 1
                    self.exchange(f, h)
                    break
                assert v < p
                if v >= t-D:
                    self.stats['early duplicate'] += 1
                    self.exchange(s, t)
                    break
            else:
                for u in range(t-D, p):
                    i = self.owner(u)
                    if i in self.high:
                        v = min((z for z in self.rows[i] if z > u), default=h)
                        if v < t:
                            self.stats['predecessor'] += 1
                            self.exchange(v, t)
                            break
                else:
                    raise AssertionError('missing successor')

        self.reserve(self.P)
        while len(self.late()) >= k:
            if self.h > D:
                assert self.left()
            else:
                self.exchange(max(max(self.rows[i]) for i in range(1, self.m)), self.h)
        while self.h <= D or self.dup():
            if self.h > D:
                assert self.left()
            else:
                i = next(i for i in self.high if min(self.rows[i]) > D)
                self.exchange(max(self.rows[i]), self.h)
        self.exchange(self.T, self.h)
        self.outs = {i for i in self.high if min(self.rows[i]) > D}
        self.r = len(self.outs)
        assert len(self.late())+self.r == k-1
        self.reserve(self.P+self.r)

    def align_many(self):
        D, b = self.D, self.b
        slots = sorted(set(range(D+1, self.T))-set(self.late()))
        for stage in range(self.r+1):
            fixed = {min(self.rows[i]) for i in self.outs}
            tail = [u for u in slots if u not in fixed]
            order_tail(tail, self.owner, self.exchange, self.stats)
            order = list(map(self.owner, tail[:b]))
            self.work = [i for i in order if i not in self.outs]
            firsts = sorted(min(self.rows[i]) for i in self.work)
            actual = {min(self.rows[i]) for i in self.outs}
            v = next((u for u in slots[:self.r] if u not in fixed), None)
            if v is None:
                assert actual == fixed
                break
            assert v == tail[0] and set(slots[:stage]) <= actual
            if v in actual:
                continue
            i = self.owner(v)
            assert v in tail[:b]
            g = max(actual)
            assert v < g <= D+b+self.k-1
            if i in self.work:
                firsts.insert(self.work.index(i), firsts.pop())
                self.rematch(firsts)
            self.stats['relocate'] += 1
            self.exchange(g, v)
        else:
            raise AssertionError('missing firsts did not settle')
        self.tail, self.order = tail+[self.T], order
        assert fixed == set(slots[:self.r])
        self.sort_early()
        # Interchange adjacent pairs. Each ordinary first follows its own row.
        def cross(j):
            self.exchange(tail[j], tail[j+1])
            self.exchange(tail[j+b], tail[j+b+1])
            order[j], order[j+1] = order[j+1], order[j]

        for pos in range(len(self.work)):
            j = order.index(self.work[pos])
            while j > pos:
                cross(j-1)
                j -= 1
        # Minimum ordinary deadline to position 2. Use the sorted firsts
        # after each adjacent interchange.
        j = min(range(len(self.work)), key=lambda i: self.ds[order[i]])
        while j != 1:
            cross(j if j < 1 else j-1)
            self.work = order[:len(self.work)]
            self.sort_early()
            j += 1 if j < 1 else -1

    def clear(self, u, held):
        active = set(self.low)-held
        self.free(u, active, set(range(1, self.P+1)))
        assert self.owner(u) in self.work

    def promote(self):
        held = {0} | {i for i in self.low if max(self.rows[i]) > self.D}
        u = next(v for v in range(self.P+1, self.D+1)
                 if self.fits(v) and self.owner(v) not in held)
        self.clear(u, held)
        dates = sorted({min(self.rows[i]) for i in self.work}-{u})
        self.rematch(dates[:1]+[u]+dates[1:])
        self.take(u)
        self.work.pop(1)
        self.frozen = {i for i in self.low if max(self.rows[i]) > self.D}
        self.sort_early()
        for j in reversed(range(2*self.b)):
            if j not in (1, self.b+1):
                self.exchange(self.tail[j], self.h)
        assert self.h == self.tail[0] and self.D < self.h <= self.D+self.k

    def move_pins(self, R):
        pool = set(self.low)-self.frozen-{R}
        allowed = set(range(self.P+1, self.a+1)).difference(
            *(self.rows[i] for i in self.frozen))
        while min(self.rows[R]) <= self.P:
            self.stats['unpin'] += 1
            Y = next(i for i in sorted(pool) if max(self.rows[i]) > self.P)
            while max(self.rows[Y]) > self.a:
                v = min(allowed-self.rows[Y])
                self.clear(v, self.frozen | {Y})
                self.simulated(max(self.rows[Y]), v)
            self.exchange(min(self.rows[R]), max(self.rows[Y]))

    def align_late(self):
        for i in sorted(self.frozen):
            self.move_pins(i)
        high = sorted(self.frozen, key=lambda i: -max(self.rows[i]))
        # Sort firsts by seconds, seconds (with firsts) by lasts.
        while True:
            order = sorted(high, key=lambda i: sorted(self.rows[i])[1])
            inv = next(((i,j) for i,j in zip(order,order[1:])
                        if min(self.rows[i]) > min(self.rows[j])), None)
            if not inv:
                break
            self.exchange(*(min(self.rows[i]) for i in inv))
        while True:
            order = sorted(high, key=lambda i: sorted(self.rows[i])[1])
            inv = next(((i,j) for i,j in zip(order,order[1:])
                        if max(self.rows[i]) > max(self.rows[j])), None)
            if not inv:
                break
            self.exchange(*(max(self.rows[i]) for i in inv))
        high = order[::-1]
        for j, i in enumerate(high):
            for idx, v in enumerate((self.a-j, 2*self.a-j)):
                u = sorted(self.rows[i])[idx]
                if u < v:
                    self.clear(v, self.frozen)
                    self.simulated(u, v)
                    self.stats['delay short'] += 1
                else:
                    assert u == v
        return high

    def designate(self, goal):
        pool = set(self.low)-self.frozen
        R = min(pool, key=lambda i: sum(u <= self.P for u in self.rows[i]))
        self.move_pins(R)
        allowed = set(range(self.P+1, self.D+1)).difference(
            *(self.rows[i] for i in self.frozen))

        def replace(i, u, v):
            self.clear(v, self.frozen | {i})
            self.simulated(u, v)

        target = set(goal)
        assert target <= allowed and need(target) <= self.a
        start = set(sorted(allowed)[:3])
        while self.rows[R] != start:
            replace(R, max(self.rows[R]), min(start-self.rows[R]))
        undo = []
        while target != start:
            u, v = max(target), min(start-target)
            undo.append((v,u))
            target ^= {u,v}
        for u,v in reversed(undo):
            replace(R, u, v)
        t = max(self.rows[R])
        self.exchange(t, self.h)
        self.take(t)

    def descend(self):
        D, a = self.D, self.a
        high = self.align_late() if D >= 2*a else []
        depth = 0
        while True:
            assert all(min(self.rows[i]) > self.P for i in self.work)
            depth += 1
            z = self.h
            assert depth <= self.k and D < z <= D+self.k
            donor = next((i for i in self.work if self.ds[i] >= z), None)
            if donor is not None:
                self.stats['long finish'] += 1
                self.exchange(min(self.rows[donor]), z)
                self.take(self.h)
                break
            candidates = [min(self.rows[i]) for i in self.outs
                          if min(self.rows[i]) < z <= self.ds[i]]
            if candidates:
                self.stats['lower long'] += 1
                self.exchange(max(candidates), z)
                continue
            if D < 2*a:
                self.stats['low finish'] += 1
                allowed = set(range(self.P+1, D+1)).difference(
                    *(self.rows[i] for i in self.frozen))
                f = max(v for v in allowed if v <= a)
                t = max(allowed)
                s = max(v for v in allowed if f < v < t and v <= f+a)
                self.designate((f,s,t))
                break
            j = sum(max(self.rows[i]) > z for i in high)
            assert z <= 3*a-j-1
            if j < len(high):
                self.stats['lower short'] += 1
                self.exchange(max(self.rows[high[j]]), z)
                continue
            self.stats['high finish'] += 1
            self.designate((a-j, 2*a-j-1, 2*a-j))
            break
        self.stats['max depth'] = max(depth, self.stats['max depth'])
        return depth

    def run(self):
        self.reduce()
        self.align_many()
        self.promote()
        return self.descend()


def check(a, m, rows, ds, stats):
    c = Induction(a, m, rows, ds, stats)
    depth = c.run()
    assert c.x is c.h is None
    assert [s[0] for s in c.trace if s[0] in ('equal','raise')] == ['raise']
    verify_word(rows, ds, c.trace)
    stats['cases'] += 1
    return depth


def generate(k, trials, tightening=False):
    rng = Random(102783+k+100*tightening)
    stats = Counter()
    for _ in range(trials):
        m = k+(k+3)//3+rng.randrange(4)
        a = m+2*k+3+rng.randrange(8)
        lo, hi = a+1+2*m-k, (3*m-k)*a//m
        D = rng.choice([lo, hi, 2*a, rng.randint(lo,hi+3)])
        b, T = D-3*m+k, 3*(D-2*m+k)
        x = rng.randint(1,a)
        y = x+rng.randint(1,a+1)
        style = rng.randrange(4)
        if style == 1:
            y = x+a+1
        if style == 2:
            x, y = a+1, rng.randint(a+2,2*a+1)
        if style == 3:
            x, y = rng.randint(a-m+1,a), 2*a+2
        if tightening:
            if style == 3:
                x = a+1
            h = y+(a+1 if x <= a and y-x <= a else rng.randint(1,a+1))
            assert need([x,y,h]) == a+1
        else:
            h = rng.choice(sorted(set(range(1,T+1))-{x,y}))
        rows = [{x,y}]
        free = set(range(1,T+1))-{x,y,h}
        for i in range(1,m):
            for attempt in range(24):
                row = []
                for j in range(3):
                    u = row[-1] if row else 0
                    cand = sorted(free & set(range(u+1,u+a+1)))
                    if not cand:
                        break
                    row.append(rng.choice(cand))
                if len(row) == 3:
                    rows.append(set(row))
                    free -= set(row)
                    break
        if len(rows) < m:
            continue
        slots = sorted(free)
        if rng.randrange(4) == 0:
            rng.shuffle(slots)
        rows.extend(set(slots[i::b]) for i in range(b))
        ds = [a]*m+[max(D,need(row)) for row in rows[m:]]
        if min(ds[m:]) != D or sum(Fraction(1,d) for d in ds) > 1:
            continue
        if tightening and style == 3:
            t = max(set(range(1,a+1))-{min(r) for r in rows[1:m]})
            i = next(i for i,row in enumerate(rows) if t in row)
            rows[0] ^= {x,t}
            rows[i] ^= {x,t}
        try:
            check(a,m,rows,ds,stats)
        except Exception:
            print(a,m,rows,ds)
            raise
    print(k,'tightening' if tightening else 'partial',dict(stats), flush=True)
    return stats



def ladder(k, pattern, stats):
    m = k+(k+3)//3
    a = m+2*k+3
    D = 2*a
    b = D-3*m+k
    extras = range(1,k)
    short = [i for i in extras if pattern == 'short' or (pattern == 'mixed' and i%2)]
    missing = [i for i in extras if i not in short]
    q = m-1-len(short)
    rows = [{1,2}]
    rows.extend({a-j,2*a-j,D+i} for j,i in enumerate(reversed(short)))
    days = sorted(set(range(3,a+1)).difference(*rows))
    # Continue past a when the first interval runs out.
    days += sorted(set(range(a+1,D+1)).difference(*rows))
    rows.extend(set(days[i:3*q:q]) for i in range(q))
    first = days[3*q:] + [D+i for i in missing]
    assert len(first) == b
    rows.extend({f,D+k+j,D+k+b+j} for j,f in enumerate(first))
    ds = [a]*m+[D]*(b-len(missing))+[D+i+1 for i in missing]
    assert check(a,m,rows,ds,stats) == k


def targeted():
    stats = Counter()
    for k in [*range(2,13),16,24]:
        for pattern in ('short','missing','mixed'):
            ladder(k,pattern,stats)
    print('ladders',dict(stats),flush=True)


    stats = Counter()
    # The first two starts are from check_hall_penultimate.targeted.
    for p, rows in [(3,[{6,10},{3,7,18},{4,8,19},{1,2,21}]),
                    (4,[{7,20},{4,8,18},{5,9,19},{1,2,3}]),
                    (6,[{6,15},{7,12,21},{8,13,22},{1,2,3}])]:
        free = sorted(set(range(1,40)).difference(*rows,{17+p}))
        rows.extend(set(free[j::9]) for j in range(9))
        ds = [12]*3+[max(need(r),17) for r in rows[3:]]
        check(12,3,rows,ds,stats)
    assert all(stats[s] for s in ('straddle','early duplicate','predecessor'))
    print('prefix',dict(stats),flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    targeted()
    for tightening in (False,True):
        totals = Counter()
        for k in range(2,10):
            batch = generate(k,100,tightening)
            del batch['max depth']
            totals.update(batch)
        print('total', 'tightening' if tightening else 'partial',dict(totals),flush=True)
