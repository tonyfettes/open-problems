#!/usr/bin/env python3
"""One short row at D=n and one long deadline strictly above D."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

from check_hall_equal_donors import Calendar, need
from check_hall_one_short import order_tail
from check_hall_penultimate import verify_word


class Single(Calendar):
    def __init__(self, a, rows, ds, stats):
        super().__init__(a, 1, rows, stats, ds)
        self.D, self.T = self.n, 3*self.n
        self.H, = [i for i in self.high if ds[i] > self.D]
        assert 6 <= a < self.D < 2*a and min(ds[1:]) == self.D
        self.k = self.D-a
        self.r = self.k+1
        assert ds[0] == a and ds[self.H] >= self.D+self.r
        assert self.x == 0
        x, y = sorted(self.rows[0])
        assert ((x <= a and y-x <= a+1) or (x == a+1 and y <= 2*a+1)
                or (x == a and y == 2*a+2))

    def normalize(self):
        D, H = self.D, self.H
        if max(self.rows[0]) <= D:
            assert min(self.rows[H]) > D and self.h > D
        elif min(self.rows[H]) > D:
            while self.h > D:
                p = self.h-D
                for i in self.high:
                    window = [v for v in self.rows[i] if p <= v < self.h]
                    if len(window) >= 2:
                        self.exchange(max(window), self.h)
                        self.stats['repeat'] += 1
                        break
                else:
                    q, = [i for i in self.high if sorted(self.rows[i])[1] <= D]
                    f, s, v = sorted(self.rows[q])
                    assert any(p <= w < self.h for w in (f,s,v))
                    self.stats["drop first"] += 1
                    self.exchange(f, self.h)
            self.exchange(max(self.rows[H]), self.h)
            self.stats['insert H'] += 1
        self.exchange(self.T, self.h)
        self.omit = max(self.rows[0]) if max(self.rows[0]) > D else min(self.rows[H])
        self.out = self.omit in self.rows[H]
        while True:
            self.tail = [None]+[v for v in range(D+1, self.T) if v != self.omit]
            order_tail(self.tail[1:], self.owner, self.exchange, self.stats)
            self.order = [None]+[self.owner(self.tail[i]) for i in range(1,self.b+1)]
            assert set(self.order[1:]) == set(self.high)
            if not self.out or self.omit <= D+self.b:
                break
            self.omit = min(self.rows[H])
            assert self.omit <= D+self.b
            self.stats['reselect'] += 1

    def rematch(self, desired):
        current = {i: min(self.rows[i]) for i in desired}
        assert self.x not in desired and set(current.values()) == set(desired.values())
        def bound(i):
            return sorted(self.rows[i])[1]-self.ds[i]
        for i in sorted(desired, key=bound, reverse=True):
            u, v = current[i], desired[i]
            if v != u:
                j = next(k for k in current if current[k] == v)
                self.exchange(u,v)
                current[i], current[j] = v,u
        assert current == desired

    def park(self, q):
        if self.x != self.order[q]:
            self.take(min(self.rows[self.order[q]]))
        assert self.x != self.H
        self.q = q

    def assign(self, q=None, special=False, move=None):
        dates = sorted(set(range(1,self.D+1))-self.rows[0])
        if move:
            u, v = move
            dates.remove(v)
            dates.append(min(u,v))
            dates.sort()
            dates[dates.index(min(u,v))] = v
        ids = [i for i in range(1,self.b+1) if i != q and
               not (self.out and self.order[i] == self.H)]
        assert len(dates) == len(ids)
        if special:
            dates[-2], dates[-1] = dates[-1], dates[-2]
        desired = {self.order[j]: v for j, v in zip(ids, dates)}
        if q is not None:
            assert self.order[q] == self.x
        self.rematch(desired)
        if move:
            self.exchange(*move)

    def exchange_positions(self, p, t):
        # H at p, an ordinary full row at its neighbor t.
        H, i = self.H, self.order[t]
        assert self.order[p] == H and self.x != i and 1 <= abs(p-t) <= 2
        if not self.out and p > t:
            self.exchange(min(self.rows[H]), min(self.rows[i]))
        for offset in ([0,self.b] if p > t else [self.b,0]):
            self.exchange(self.tail[p+offset], self.tail[t+offset])
        if not self.out and p < t:
            self.exchange(min(self.rows[H]), min(self.rows[i]))
        self.order[p], self.order[t] = i, H

    def place(self):
        p = self.order.index(self.H)
        self.assign(self.q)
        while p != self.k:
            step = 1 if p < self.k else -1
            t = p+step
            if t == self.q:
                self.stats['jump'] += 1
                t += step
            self.exchange_positions(p,t)
            p = t

    def release(self):
        r, D = self.r, self.D
        assert self.order[self.k] == self.H
        u = min(self.rows[self.H])
        self.exchange(u,self.T)
        if self.out:
            assert u == D+1 and self.rows[0] == {1,r,D}
            self.exchange(D,D+1)
            u = D
        assert self.rows[0] == {1,r,D+1}
        self.take(u)

    def prefix(self):
        D, b, r = self.D, self.b, self.r
        u = next(v for v in range(1,D+1) if self.fits(v))
        self.take(u)
        while self.rows[0] != {1,2,3}:
            self.exchange(max(self.rows[0]), min({1,2,3}-self.rows[0]))
        self.park(b if self.order[b] != self.H else b-1)
        self.place()
        self.park(b)
        self.assign(b)
        for v in range(self.omit-1,D,-1):
            if self.owner(v) != self.H:
                self.exchange(v, v+1)
        assert self.rows[self.H] == {D+1,D+r,2*D+self.k}
        if r > 3:
            self.assign(b, move=(2,r))
        self.assign(b, move=(2 if r == 3 else 3,D))
        self.assign(b)
        self.release()

    def endpoint(self):
        D = self.D
        self.assign()
        p = self.order.index(self.H)
        while p > 1:
            self.exchange_positions(p,p-1)
            p -= 1
        self.exchange(1,self.T)
        self.take(D+1)
        self.exchange(2*D,1)
        self.exchange(D-1,2)
        self.exchange(D-1,D)
        self.exchange(D+2,2*D)
        self.take(D+2)

    def promote(self):
        a, D, H = self.a, self.D, self.H
        x, y = sorted(self.rows[0])
        exceptional = y == 2*a+2
        u = y-a if (exceptional or y-x == a+1) else 1
        assert self.fits(u) and u <= D
        if self.owner(u) == H:
            if u == D:
                v = max(t for t in range(1,D) if t != x)
                self.exchange(v,u)
                self.stats['free D'] += 1
                self.take(u)
            else:
                v = next(t for t in range(u+1,D+1) if self.fits(t))
                self.take(v)
                self.exchange(v,u)
                self.stats['substitute'] += 1
        else:
            self.take(u)
        if exceptional:
            self.exchange(x,2)
        elif u > 1 and x != 1:
            self.exchange(x,1)
        return exceptional

    def late(self):
        exceptional = self.promote()
        D, b, H, r = self.D, self.b, self.H, self.r
        y = max(self.rows[0])
        if self.order[b] == H and y == D+b:
            self.stats['back pair'] += 1
            if self.x == self.order[b-1]:
                self.assign(b-1)
            self.park(b-2)
            self.assign(b-2, special=True)
            self.exchange(y-1,y)
            y -= 1
        self.park(b if self.order[b] != H else b-1)
        self.assign(self.q)
        if exceptional:
            self.exchange(y-1,y)
            y -= 1
            self.exchange(self.a+2,self.a+1)
            self.exchange(2,1)
            self.assign(self.q)
        assert 1 in self.rows[0]
        for v in range(y-1, D, -1):
            self.exchange(v,v+1)
        s = sorted(self.rows[0])[1]
        if s != r:
            self.assign(self.q, move=(s,r))
        self.tail = [None]+list(range(D+2,self.T))
        self.place()
        self.rematch({self.order[i]: (self.q+1 if i == self.k else i+1)
                      for i in range(1,b+1) if i != self.q})
        self.release()

    def solve(self):
        self.normalize()
        if self.out:
            self.stats['prefix'] += 1
            self.prefix()
        elif max(self.rows[0]) == 2*self.D:
            self.stats['endpoint'] += 1
            self.endpoint()
        else:
            self.stats['late'] += 1
            self.late()

def check(a,rows,ds,stats):
    c = Single(a, rows, ds, stats)
    try:
        c.solve()
        verify_word(rows, ds, c.trace)
        assert c.h is c.x is None
        eq = sum(t[0] == 'equal' for t in c.trace)
        assert sum(t[0] == 'raise' for t in c.trace) == 1
        stats['cases'] += 1
        stats['max equal'] = max(stats['max equal'], eq)
        assert eq <= 2
    except Exception:
        print(a,rows,ds,c.trace[-10:],c.rows,c.h,c.x,c.order,flush=True)
        raise


def ordered(max_a=7):
    stats = Counter()
    for a in range(6,max_a+1):
        for D in range(a+1,2*a):
            b, T = D-1, 3*D
            for x, y in combinations(range(1,2*a+3),2):
                if not ((x <= a and y-x <= a+1) or (x == a+1 and y <= 2*a+1)
                        or (x == a and y == 2*a+2)):
                    continue
                for omit in ([y] if y > D else range(D+1,T)):
                    v = [i for i in range(D+1,T) if i != omit]
                    for hpos in range(b):
                        f = sorted(set(range(1,D+1))-{x,y})
                        if y <= D:
                            f.insert(hpos, omit)
                        rows = [{x,y}]+[{f[i],v[i],v[i+b]} for i in range(b)]
                        if any(need(row)>D for i,row in enumerate(rows[1:]) if i!=hpos):
                            continue
                        ds = [a]+[D]*b
                        ds[hpos+1] = max(2*D-a+1,need(rows[hpos+1]))
                        check(a,rows,ds,stats)
        print("ordered through", a, dict(stats), flush=True)


def samples(trials=6000, actual=False):
    rng = Random(772890+actual)
    stats = Counter()
    for _ in range(trials):
        a = rng.randint(6,18)
        D = rng.randint(a+1,2*a-1)
        T = 3*D
        x = rng.randint(1,a)
        style = rng.randrange(4)
        if style == 0:
            y = x+rng.randint(1,a)
        elif style == 1:
            y = x+a+1
        elif style == 2:
            x,y = a+1,rng.randint(a+2,2*a+1)
        else:
            x,y = (a+1 if actual else a),2*a+2
        if actual:
            h = y+(a+1 if style == 0 else rng.randint(1,a+1))
            assert need([x,y,h]) == a+1
        else:
            h = rng.choice(sorted(set(range(1,T+1))-{x,y}))
        free = sorted(set(range(1,T+1))-{h,x,y})
        for j in range(10):
            H = set(rng.sample(free,3))
            dates = sorted(set(free)-H)
            rows = [{x,y},H]+[set(dates[i::D-2]) for i in range(D-2)]
            if all(need(row) <= D for row in rows[2:]):
                break
        else:
            continue
        d = max(need(H), (a*D+2*a-D-1)//(2*a-D))
        assert Fraction(1,a)+Fraction(1,d)+Fraction(D-2,D) <= 1
        ds = [a,d]+[D]*(D-2)
        # Perturb the row order without moving the prescribed hole or X.
        for j in range(3*D):
            i,k = rng.sample(range(1,D),2)
            u,v = rng.choice(sorted(rows[i])), rng.choice(sorted(rows[k]))
            if need(rows[i] ^ {u,v}) <= ds[i] and need(rows[k] ^ {u,v}) <= ds[k]:
                rows[i] ^= {u,v}
                rows[k] ^= {u,v}
        if actual and style == 3:
            i = next(i for i in range(1,D) if a in rows[i])
            rows[i] ^= {a,a+1}
            rows[0] ^= {a,a+1}
        check(a,rows,ds,stats)
    print('tightenings' if actual else 'partial',dict(stats),flush=True)


def special():
    stats = Counter()
    for a in range(6,41):
        D = a+2
        rows = [{1,D},{2*D,2*D+1,3*D}]
        rows.extend({v,D+v,2*D+v} for v in range(2,D))
        check(a, rows, [a,2*D]+[D]*(D-2), stats)
    print('necessary strict transfer',dict(stats),flush=True)


def early_helper():
    # Match all ordinary positions first. Give H the smallest feasible first.
    stats = Counter()
    for a in range(6,13):
        for D in range(a+1,2*a):
            for x in range(1,a+2):
                for y in range(D+1,2*a+3):
                    if not ((x <= a and y-x <= a+1) or (x == a+1 and y <= 2*a+1)
                            or (x == a and y == 2*a+2)):
                        continue
                    first = sorted(set(range(1,D+1))-{x})
                    tail = sorted(set(range(D+1,3*D))-{y})
                    b = D-1
                    for p in range(b):
                        for z in first:
                            f = [t for t in first if t != z]
                            f.insert(p,z)
                            if all(tail[i]-f[i] <= D for i in range(b) if i != p):
                                rows = [{x,y}]+[{f[i],tail[i],tail[b+i]} for i in range(b)]
                                ds = [a]+[D]*b
                                ds[p+1] = max(need(rows[p+1]), 2*D-a+1)
                                check(a,rows,ds,stats)
                                break
    print('early helper',dict(stats),flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    special()
    samples()
    samples(actual=True)
    early_helper()
    ordered(7)
