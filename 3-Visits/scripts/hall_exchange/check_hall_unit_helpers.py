#!/usr/bin/env python3
"""D=n, all long deadlines D or D+1. Replay the two-helper rotation."""
from collections import Counter
from fractions import Fraction
from random import Random

from check_hall_equal_donors import Calendar, need
from check_hall_one_short import order_tail
from check_hall_penultimate import verify_word
from check_hall_single_helper import Single


class Unit(Single):
    def __init__(self,a,rows,ds,stats):
        Calendar.__init__(self,a,1,rows,stats,ds)
        self.D, self.T = self.n, 3*self.n
        self.k = self.D-a
        self.helpers = {i for i in self.high if ds[i] == self.D+1}
        assert 6 <= a < self.D < 2*a and self.x == 0 and ds[0] == a
        assert set(ds[1:]) == {self.D,self.D+1} and len(self.helpers) >= self.k+1
        x,y = sorted(self.rows[0])
        assert ((x <= a and y-x <= a+1) or (x == a+1 and y <= 2*a+1)
                or (x == a and y == 2*a+2))
        # If a row misses the prefix, only that row can start at D+1.
        self.H = next((i for i in self.high if min(rows[i]) > self.D),None)
        if self.H is None:
            assert max(rows[0]) > self.D
            self.H = min(self.helpers)

    def sort(self, donor=None):
        # Assign the largest first to donor if specified.
        order = [i for i in self.order[1:] if i != self.x and min(self.rows[i]) <= self.D]
        f = sorted(min(self.rows[i]) for i in order)
        if donor is not None:
            order.remove(donor)
            order.append(donor)
        self.rematch(dict(zip(order,f)))

    def front(self, lo, hi):
        # All participating positions are full and have prefix firsts.
        for t in range(lo,hi+1):
            p = next(i for i in range(t,self.b+1) if self.order[i] in self.helpers)
            self.H = self.order[p]
            while p > t:
                self.exchange_positions(p,p-1)
                p -= 1

    def endpoint(self):
        D = self.D
        self.sort()
        self.front(1,2)
        self.exchange(1,self.T)
        self.take(D+1)
        self.exchange(2*D,1)
        self.exchange(D-1,2)
        self.exchange(D-1,D)
        self.take(D)
        self.exchange(1,2*D)
        self.take(1)

    def late(self):
        x,y = sorted(self.rows[0])
        a, D = self.a, self.D
        exceptional = y == 2*a+2
        u = y-a if (exceptional or y-x == a+1) else 1
        self.take(u)
        if exceptional:
            self.exchange(x,2)
        elif u > 1 and x != 1:
            self.exchange(x,1)
        # Use the last position if the defect is ordinary, otherwise the
        # last helper. A later second has a large enough first in both cases.
        q = (max(self.order.index(i) for i in self.helpers)
             if self.x in self.helpers else self.b)
        if self.x != self.order[q]:
            self.take(min(self.rows[self.order[q]]))
        assert q >= sorted(self.rows[0])[1]-1 >= y-D
        self.sort()
        if exceptional:
            self.exchange(y-1,y)
            y -= 1
            self.exchange(a+2,a+1)
            self.exchange(2,1)
            self.sort()
        for t in range(y-1,D,-1):
            self.exchange(t,t+1)
        # Turn the late short date into a helper first.
        i = min(self.helpers-{self.x})
        self.exchange(D+1,min(self.rows[i]))

    def prepare(self):
        D, b = self.D, self.b
        while self.rows[0] != {1,2,3}:
            self.exchange(max(self.rows[0]),min({1,2,3}-self.rows[0]))
        M = self.owner(D+1)
        assert M in self.helpers
        self.tail = [None]+list(range(D+2,self.T))
        if self.x not in self.helpers:
            j = next(i for i in reversed(self.order[1:]) if i != M)
            if j != self.x:
                self.take(min(self.rows[j]))
            if self.x not in self.helpers:
                i = min(self.helpers-{M})
                self.sort(i)
                self.take(D)
                self.stats['use D'] += 1
        assert self.x in self.helpers
        # Make the rightmost helper start at D+1.
        p = max(self.order.index(i) for i in self.helpers)
        H = self.order[p]
        if H == self.x:
            self.take(D+1)
        elif H != M:
            self.exchange(min(self.rows[H]),D+1)
        self.H, self.out = H, True
        self.sort()
        while p < b:
            self.exchange_positions(p,p+1)
            p += 1
        # Fill the deficient helper, move it to 1, return D+1.
        q = self.order.index(self.x)
        if q != 1:
            self.take(D+1)
            self.H = self.order[q]
            while q > 1:
                self.exchange_positions(q,q-1)
                q -= 1
            self.take(D+1)
        assert self.x == self.order[1] and self.owner(D+1) == self.order[b]
        self.out = False
        self.sort()
        self.front(2,self.k)
        s = self.k+2
        if s != 3:
            # Sorted assignment after replacing s by 3.
            dates = sorted(set(range(3,D+1))-{s})
            self.rematch(dict(zip(self.order[2:b],[s]+dates[1:])))
            self.exchange(3,s)
        self.sort()
        assert self.rows[0] == {1,2,s}

    def shift(self):
        D, b = self.D, self.b
        for j in range(2*b,0,-1):
            if j in (b+1,1):
                self.take(D+1)
                self.exchange(D+1+j,self.h)
                self.take(D+1)
            else:
                self.exchange(D+1+j,self.h)
        assert self.h == D+2
        self.exchange(2,D+2)
        self.take(2)

    def solve(self):
        self.normalize()
        if self.out:
            self.stats['prefix'] += 1
            u = next(i for i in range(1,self.D+1) if self.fits(i))
            self.take(u)
        elif max(self.rows[0]) == 2*self.D:
            self.stats['endpoint'] += 1
            self.endpoint()
            return
        else:
            self.stats['late'] += 1
            self.late()
        self.prepare()
        self.shift()


def replay(a,rows,ds,stats):
    c = Unit(a,rows,ds,stats)
    try:
        c.solve()
        verify_word(rows,ds,c.trace)
        assert c.x is c.h is None
        eq = sum(t[0]=='equal' for t in c.trace)
        strict = sum(t[0]=='raise' for t in c.trace)
        stats['cases'] += 1
        stats['max equal'] = max(stats['max equal'],eq)
        stats['max transfers'] = max(stats['max transfers'],eq+strict)
        assert strict <= 2 and eq+strict <= 10
    except Exception:
        print(a,rows,ds,c.trace[-15:],c.rows,c.h,c.x,c.order,flush=True)
        raise


def ordered():
    from itertools import combinations
    stats = Counter()
    a = 6
    for D in range(a+1,2*a):
        b = D-1
        for x,y in combinations(range(1,2*a+3),2):
            if not ((x <= a and y-x <= a+1) or (x == a+1 and y <= 2*a+1)
                    or (x == a and y == 2*a+2)):
                continue
            for m in ([None] if y>D else range(b)):
                f = sorted(set(range(1,D+1))-{x,y})
                if m is not None:
                    f.insert(m,D+1)
                v = sorted(set(range(D+1,3*D))-{max(D+1,y)})
                rows = [{x,y}]+[{f[i],v[i],v[b+i]} for i in range(b)]
                if max(map(need,rows[1:])) > D+1:
                    continue
                required = {i for i in range(1,D) if need(rows[i])>D}
                left = sorted(set(range(1,D))-required)
                p = max(D-a+1,len(required))
                if p >= b:
                    continue
                for extra in combinations(left,p-len(required)):
                    helpers = required | set(extra)
                    ds = [a]+[D+(i in helpers) for i in range(1,D)]
                    replay(a,rows,ds,stats)
    print('ordered',dict(stats),flush=True)


def random_cases(trials=5000, actual=False):
    rng = Random(93117+actual)
    stats = Counter()
    for _ in range(trials):
        a = rng.randint(6,18)
        D = rng.randint(a+1,2*a-2)
        b = D-1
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
            h = y+(a+1 if style==0 else rng.randint(1,a+1))
            assert need([x,y,h]) == a+1
        else:
            h = rng.choice(sorted(set(range(1,3*D+1))-{x,y}))
        v = sorted(set(range(1,3*D+1))-{x,y,h})
        rows = [{x,y}]+[set(v[i::b]) for i in range(b)]
        if max(map(need,rows[1:]))>D+1:
            continue
        helpers = {i for i in range(1,D) if need(rows[i])>D}
        lower = max(len(helpers), ((D-a)*(D+1)+a-1)//a)
        if lower >= b:
            continue
        count = rng.randint(lower,b-1)
        helpers.update(rng.sample(sorted(set(range(1,D))-helpers),count-len(helpers)))
        ds = [a]+[D+(i in helpers) for i in range(1,D)]
        assert sum(Fraction(1,d) for d in ds) <= 1
        for j in range(4*D):
            i,k = rng.sample(range(1,D),2)
            u,v = rng.choice(sorted(rows[i])),rng.choice(sorted(rows[k]))
            if need(rows[i] ^ {u,v}) <= ds[i] and need(rows[k] ^ {u,v}) <= ds[k]:
                rows[i] ^= {u,v}
                rows[k] ^= {u,v}
        if actual and style == 3:
            i = next(i for i in range(1,D) if a in rows[i])
            rows[i] ^= {a,a+1}
            rows[0] ^= {a,a+1}
        replay(a,rows,ds,stats)
    print('tightenings' if actual else 'partial',dict(stats),flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    random_cases()
    random_cases(actual=True)
    ordered()
