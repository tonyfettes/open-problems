#!/usr/bin/env python3
"""Monotone completion in the saturated (a,2a) case."""
from collections import Counter
from random import Random

from check_hall_equal_donors import Calendar, need
from check_hall_one_short import order_tail
from check_hall_penultimate import verify_word


class Saturated(Calendar):
    def __init__(self, a, rows, stats):
        m = 2*a-len(rows)
        assert m >= 2 and a-m >= 1
        ds = [a]*m+[2*a]*(len(rows)-m)
        super().__init__(a, m, rows, stats, ds)
        self.D, self.T, self.r = 2*a, 3*self.n, a-m
        assert self.x == 0
        x,y = sorted(rows[0])
        assert ((x <= a and y-x <= a+1) or (x == a+1 and y <= 2*a+1)
                or (1 <= x <= 2*a < y <= 3*a and y-2*a <= (x-1)%a+1))
        self.rigid = (y-x)%a == 0
        stats['tail pair' if y > 2*a else 'late' if x > a
              else 'gap' if y-x > a else 'legal'] += 1

    def inside(self, i):
        return max(self.rows[i]) <= self.D

    def pairs(self, labels):
        # Only these full rows participate. They each have one first through D.
        slots = sorted(v for i in labels for v in self.rows[i] if v > self.D)
        n = len(labels)
        assert len(slots) == 2*n
        order_tail(slots, self.owner, self.exchange, self.stats)
        self.order = list(map(self.owner, slots[:n]))
        assert set(self.order) == set(labels)

    def rematch(self, old=None, new=None):
        # Assign firsts in order. For a planned exchange, both old and new
        # must be accepted at the same position.
        dates = {min(self.rows[i]) for i in self.order}
        if old is not None:
            assert old in dates and new not in dates
            dates.remove(old)
            dates.add(min(old,new))
        dates = sorted(dates)
        if old is not None:
            dates[dates.index(min(old,new))] = old
        for i,v in reversed(list(zip(self.order,dates))):
            self.exchange(min(self.rows[i]),v)

    def swap_first(self, u, v):
        assert self.owner(v) in self.order
        self.rematch(v,u)
        self.exchange(u,v)

    def to_firsts(self, group, Q=None):
        # Match B phases to A phases. A single B date of Q can be in the way.
        group.sort(key=lambda i:sorted(self.rows[i])[1])
        self.sort_column(group,0)
        for i in group[::-1]:
            f,s,_ = sorted(self.rows[i])
            if s == self.a+f:
                continue
            if self.owner(self.a+f) == Q:
                self.stats['B on Q'] += 1
                self.exchange(s,self.a+f)
            else:
                self.swap_first(s,self.a+f)

    def prepare(self):
        a,D = self.a,self.D
        x,y = sorted(self.rows[0])
        Q = next((i for i in range(1,self.m) if self.inside(i)),None)
        M = next((i for i in self.high if sorted(self.rows[i])[1] <= D),None)
        assert (Q is not None)+(M is not None)+(self.h <= D) == (y > D)
        if y > D:
            if Q is not None:
                self.stats['already Q'] += 1
            elif self.h <= D:
                self.stats['prefix hole'] += 1
                Q = 1
                self.exchange(max(self.rows[Q]),self.h)
            else:
                self.stats['duplicate'] += 1
                Q = 1
                if max(self.rows[M]) < max(self.rows[Q]):
                    self.stats['duplicate last earlier'] += 1
                self.exchange(max(self.rows[Q]),min(self.rows[M]))
        assert self.h > D
        self.exchange(self.T,self.h)
        self.pairs(self.high)

        if y <= D:
            full = list(range(1,self.m))
            donor = next((i for i in full if self.fits(min(self.rows[i]))),None)
            if self.rigid or donor is None:
                self.to_firsts(full)
            full.sort(key=lambda i: sorted(self.rows[i])[1])
            self.delay_lasts(full)
            if self.rigid:
                self.stats['direct'] += 1
                return x,None
            if donor is not None:
                self.take(min(self.rows[donor]))
            else:
                self.stats['only B'] += 1
                self.take(sorted(self.rows[1])[1])
            Q = 0

        self.Q = Q
        self.S = self.x
        assert self.S in self.low and self.inside(Q)
        while max(self.rows[Q]) > a:
            v = next((v for v in range(1,a+1) if self.owner(v) in self.high),None)
            if v is None:
                assert self.r == 1 and min(self.rows[self.S]) <= a
                assert sorted(self.rows[Q])[1] <= a
                self.stats['two A'] += 1
                break
            self.exchange(max(self.rows[Q]),v)
        self.others = sorted(set(self.low)-{Q,self.S}, key=lambda i: sorted(self.rows[i])[1])
        return self.align()

    def delay_lasts(self, order, blocked=None):
        # Short rows are in increasing order of their targets.
        # Sort lasts by target. Then greedily delay them, starting on the right.
        D = self.D
        self.sort_column(order,2)
        right = self.a+1
        for i in reversed(order):
            f,s,t = sorted(self.rows[i])
            target = min(s-self.a,right-1)
            if target == blocked:
                target -= 1
                self.stats['blocked target'] += 1
            assert t <= D+target
            while t < D+target:
                u = t+1
                if u-D == blocked:
                    u += 1
                    self.stats['jump'] += 1
                assert self.owner(u) in self.order and u <= D+target
                self.exchange(t,u)
                t = u
            right = target

    def sort_column(self, order, col):
        while True:
            dates = [sorted(self.rows[i])[col] for i in order]
            inv = next(((u,v) for u,v in zip(dates,dates[1:]) if u>v),None)
            if not inv:
                break
            self.exchange(*inv)
            self.stats['sort short'] += 1

    def align(self):
        Q,S,a,D = self.Q,self.S,self.a,self.D
        u,t = sorted(self.rows[S])
        k = u if u <= a else u-a
        l = t-D
        assert 1 <= l <= k <= a
        if u <= a:
            self.stats['hold A'] += 1
            self.to_firsts(self.others,Q)
        else:
            self.stats['hold B'] += 1
            self.sort_column(self.others,0)
            for i in self.others:
                f,s,_ = sorted(self.rows[i])
                if f != s-a:
                    assert self.owner(s-a) in self.high or self.owner(s-a)==Q
                    self.exchange(f,s-a)

        E = {min(self.rows[i]) for i in self.others}
        assert k not in E
        self.delay_lasts(self.others,l)
        C = {max(self.rows[i])-D for i in self.others+[S]}
        assert E <= C
        R = E|{k}
        q = min(set(range(1,a+1))-R)
        W = R|{q}
        assert all(sum(v<=j for v in W) >= sum(v<=j for v in C) for j in range(1,a+1))

        if q not in self.rows[Q]:
            assert max(self.rows[Q]) > q
            self.exchange(max(self.rows[Q]),q)
        if u <= a:
            v,w = sorted(self.rows[Q]-{q})
            if w != a+q:
                self.swap_first(w,a+q)
            self.swap_first(v,a+k)
            mate = a+k
        else:
            if k not in self.rows[Q]:
                self.swap_first(max(self.rows[Q]-{q}),k)
            v, = self.rows[Q]-{q,k}
            self.swap_first(v,a+q)
            mate = k

        assert self.rows[Q] == {q,a+q,mate}
        if k == l:
            assert C == R
            return q,mate
        self.take(mate)
        assert self.x == Q and self.rows[Q] == {q,a+q}
        self.delay_lasts(sorted(self.others+[S],key=lambda i:min(self.rows[i])))
        return q,None

    def run(self):
        q,mate = self.prepare()
        self.rematch()
        slots = sorted((v for i in self.order for v in self.rows[i] if v > self.D),
                       reverse=True)
        assert self.D+q in slots
        for v in slots:
            self.exchange(v,self.h)
            if v == self.D+q:
                break
        assert self.h == self.D+q
        if mate is not None:
            self.exchange(mate,self.h)
        self.take(self.h)
        assert all(sorted(self.rows[i]) == [min(self.rows[i])+j*self.a for j in range(3)]
                   for i in self.low)


def check(a, rows, stats):
    c = Saturated(a,rows,stats)
    c.run()
    assert c.x is c.h is None
    kinds = [s[0] for s in c.trace if s[0] in ('raise','equal')]
    assert kinds == ([] if c.rigid else ['equal'])
    verify_word(rows,c.ds,c.trace)
    stats['cases'] += 1


def duplicate_case(m, r):
    a,x = m+r,r+1
    D,b = 2*a,2*r
    rows = [{x,D+2}]
    rows.extend({i+1,a+i,D+i} for i in range(x,a))
    rows.append({1,2,D+1})
    left = sorted(set(range(1,3*(m+b))).difference(*rows))
    rows.extend(set(left[i::b-1]) for i in range(b-1))
    return rows


def perturb(rows,a,m,rng):
    # Change the order, the location of the hole and the tail pairing.
    free, = set(range(1,3*len(rows)+1)).difference(*rows)
    days = [v for v in range(1,3*len(rows)+1) if v not in rows[0]]
    who = {v:i for i,row in enumerate(rows) for v in row}
    for _ in range(5*len(rows)):
        u,v = rng.sample(days,2)
        if u == free:
            u,v = v,u
        i,j = who[u],who.get(v)
        if i == j or need(rows[i]^{u,v}) > (a if i<m else 2*a):
            continue
        if j is not None and need(rows[j]^{u,v}) > (a if j<m else 2*a):
            continue
        rows[i] ^= {u,v}
        who[v] = i
        if j is not None:
            rows[j] ^= {u,v}
            who[u] = j
        else:
            del who[u]
            free = u


def generate(m,r,style,mode,rng,actual=False):
    a,b = m+r,2*r
    D,T = 2*a,3*(m+b)
    if style == 'legal':
        x = rng.randint(1,a)
        y = rng.randint(x+1,x+a)
    elif style == 'gap':
        x = rng.randint(1,a-1)
        y = x+a+1
    elif style == 'late':
        x,y = a+1,rng.randint(a+2,D)
    elif style == 'end gap':
        x,y = a,D+1
    elif style == 'end late':
        x,y = a+1,D+1
    else:
        x,y = (a+1 if actual else rng.randint(r+1,a)),D+2
    rows = [{x,y}]
    days = set(range(1,T+1))-{x,y}
    h = T
    if actual:
        h = y+(a+1 if x <= a and y-x <= a else rng.randint(1,a+1))
        assert need([x,y,h]) == a+1
    elif mode == 'hole':
        h = rng.choice(sorted(days & set(range(1,D+1))))
    days.remove(h)
    if mode == 'short':
        row = set(rng.sample(sorted(days & set(range(1,a+1))),3))
        rows.append(row)
        days -= row
    dup = mode in ('early','late')
    if dup:
        p = rng.choice(sorted(days & set(range(1,a+1))))
        s = rng.choice(sorted(days & (set(range(1,a+1)) if mode=='early'
                                      else set(range(a+1,D+1)))-{p}))
        v = sorted(days & set(range(D+1,D+max(p,s)+1)))
        if not v:
            return
        extra = {p,s,rng.choice(v)}
        days -= extra
    cols = [sorted(t-i*a for t in days if i*a<t<=(i+1)*a) for i in range(3)]
    fs = sorted(rng.sample(cols[0],m-len(rows)))
    for f in fs:
        js = [i for i in cols[1] if i<=f]
        if not js:
            return
        j = rng.choice(js) if rng.randrange(6)==0 else js[-1]
        ls = [i for i in cols[2] if i<=j]
        if not ls:
            return
        l = rng.choice(ls) if rng.randrange(6)==0 else ls[-1]
        row = {f,a+j,D+l}
        cols[1].remove(j)
        cols[2].remove(l)
        rows.append(row)
        days -= row
    if dup:
        rows.append(extra)
    days = sorted(days)
    q = b-int(dup)
    rows.extend(set(days[i::q]) for i in range(q))
    assert len(rows) == m+b
    if any(need(row)>D for row in rows[m:]):
        return
    if actual and style == 'exceptional':
        v = max(set(range(1,a+1))-{min(row) for row in rows[1:m]})
        i = next(i for i,row in enumerate(rows) if v in row)
        rows[i] ^= {x,v}
        rows[0] ^= {x,v}
    if not actual and rng.randrange(2):
        perturb(rows,a,m,rng)
    return rows


def samples(trials,actual=False):
    rng = Random(108992+actual)
    stats = Counter()
    for attempt in range(trials):
        m,r = rng.randint(2,15),rng.randint(5,11)
        style = rng.choice(['legal','gap','late','end gap','end late','exceptional'])
        mode = ('tight' if style in ('legal','gap','late') else
                rng.choice(['early','late','short']+([] if actual else ['hole'])))
        rows = generate(m,r,style,mode,rng,actual)
        if rows:
            try:
                check(m+r,rows,stats)
            except Exception:
                print('failure',m,r,style,mode,rows)
                raise
    print('tightenings' if actual else 'partial',dict(stats),flush=True)
    return stats


def targeted():
    stats = Counter()
    for m in [*range(2,21),32,64]:
        check(m+5,duplicate_case(m,5),stats)
    print('duplicates',dict(stats),flush=True)


def tail_pairs():
    # Generate the auxiliary state itself, including nonstandard pairs.
    rng = Random(52833)
    stats = Counter()
    for m in range(2,12):
        for r in (1,2,3,5,8):
            a,D,b = m+r,2*(m+r),2*r
            for _ in range(48):
                R = set(rng.sample(range(1,a+1),m-1))
                q = min(set(range(1,a+1))-R)
                k = rng.choice(sorted(R))
                E = R-{k}
                l = rng.randint(1,k)
                if l not in E:
                    other = sorted(E)
                else:
                    free = set(range(1,l))-E
                    if not free:
                        continue
                    other = sorted((E-{l}) | {max(free)})
                u,v = (k,a+k) if rng.randrange(2) else (a+k,k)
                rows = [{u,D+l},{q,a+q,v}]
                rows.extend({i,a+i,D+j} for i,j in zip(sorted(E),other))
                slots = sorted(set(range(1,3*(m+b))).difference(*rows))
                rows.extend(set(slots[i::b]) for i in range(b))
                if rng.randrange(2):
                    perturb(rows,a,m,rng)
                try:
                    check(a,rows,stats)
                except Exception:
                    print('tail failure',m,r,rows)
                    raise
    print('tail pairs',dict(stats),flush=True)


def exhaustive():
    # Every state at a=3,m=2 (up to swapping the two long labels).
    from itertools import combinations
    stats = Counter()
    dates = set(range(1,13))
    for x,y in combinations(range(1,9),2):
        if not ((x <= 3 and y-x <= 4) or (x == 4 and y <= 7)
                or (x in (2,3) and y == 8)):
            continue
        for row in combinations(sorted(dates-{x,y}),3):
            if need(row)>3:
                continue
            rest = dates-{x,y}-set(row)
            for h in sorted(rest):
                low = min(rest-{h})
                for v,w in combinations(sorted(rest-{h,low}),2):
                    A = {low,v,w}
                    B = rest-{h}-A
                    if need(A)<=6 and need(B)<=6:
                        check(3,[{x,y},set(row),A,B],stats)
    print('exhaustive',dict(stats),flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    exhaustive()
    targeted()
    tail_pairs()
    samples(16000)
    samples(16000,True)
