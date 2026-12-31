#!/usr/bin/env python3
"""Repair when one long row has arbitrary extra time at D=2a, delta=m."""
from collections import Counter
from random import Random

from check_hall_equal_donors import Calendar, need
from check_hall_one_short import order_tail
from check_hall_penultimate import verify_word
from check_hall_saturated import Saturated


class Helper(Saturated):
    def __init__(self, a, rows, d, stats):
        m = 2*a-len(rows)
        assert m >= 2 and a-m >= 4 and d > 2*a
        self.H = len(rows)-1
        ds = [a]*m+[2*a]*(self.H-m)+[d]
        Calendar.__init__(self,a,m,rows,stats,ds)
        self.D, self.T, self.r = 2*a, 3*self.n, a-m
        assert self.x == 0
        x,y = sorted(rows[0])
        assert ((x <= a and y-x <= a+1) or (x == a+1 and y <= 2*a+1)
                or (1 <= x <= 2*a < y <= 3*a and y-2*a <= (x-1)%a+1))

    def rematch(self, old=None, new=None):
        # For planned swaps use actual bounds. For a shift use pair order.
        order = self.order
        dates = {min(self.rows[i]) for i in order}
        bounds = {i: sorted(self.rows[i])[1]-self.ds[i] for i in order}
        by_bound = sorted(order,key=bounds.get)
        if old is None:
            desired = dict(zip(order,sorted(dates)))
        else:
            assert old in dates and new not in dates
            desired = dict(zip(by_bound,sorted((dates-{old}) | {min(old,new)})))
            for i,v in desired.items():
                if v == min(old,new):
                    desired[i] = old
                    break
        if by_bound != order:
            self.stats['bounds reordered'] += 1
        for i in reversed(by_bound):
            self.exchange(min(self.rows[i]),desired[i])

    def prefix_shorts(self):
        return [i for i in self.low if i != self.x and self.inside(i)]

    def regular_shorts(self):
        return [i for i in self.low if i != self.x and not self.inside(i)]

    def duplicates(self):
        return [i for i in self.high if sorted(self.rows[i])[1] <= self.D]

    def board(self, omit=None):
        assert self.h > self.D
        self.exchange(self.T,self.h)
        self.fixed = min(self.rows[self.H])
        self.players = [i for i in self.high if i != omit]
        v = self.slots()
        b = len(self.players)
        assert len(v) == 2*b
        order_tail(v,self.owner,self.exchange,self.stats)
        seq = list(map(self.owner,v[:b]))
        j = seq.index(self.H)
        for k in range(j,b-1):
            self.exchange(v[k],v[k+1])
            self.exchange(v[b+k],v[b+k+1])
        self.order = [self.owner(u) for u in v[:b-1]]
        assert self.owner(v[b-1]) == self.H
        if min(self.rows[self.H]) != self.fixed:
            self.stats['cross fixed'] += 1

    def slots(self):
        return sorted(v for i in self.players for v in self.rows[i]
                      if v > self.D and v != self.fixed)

    def finish_board(self, q, release, complete=False):
        # Shift only the selected tail pairs, leaving the fixed helper date.
        self.rematch()
        v = self.slots()
        assert self.D+q in v
        for u in reversed(v):
            self.exchange(u,self.h)
            if u == self.D+q:
                break
        assert self.h == self.D+q
        self.exchange(release,self.h)
        assert self.h <= self.D
        if complete:
            self.stats['direct board'] += 1
            self.take(self.h)
        else:
            self.exchange(max(self.rows[self.H]),self.h)

    def compress(self, group):
        # Entire prefix triples, possibly including an ordinary long triple.
        while True:
            t = max(v for i in group for v in self.rows[i])
            u = min(min(self.rows[i]) for i in self.order)
            if u >= t:
                break
            self.exchange(t,u)
        assert all(max(self.rows[i]) <= self.a for i in group)

    def adjust(self, group, blocked, pads):
        # Align A and B, then right-justify C except for the blocked dates.
        group.sort(key=lambda i:sorted(self.rows[i])[1])
        if min(self.rows[self.x]) <= self.a:
            self.to_firsts(group)
        else:
            self.sort_column(group,0)
            for i in group:
                f,s,t = sorted(self.rows[i])
                if f != s-self.a:
                    assert self.owner(s-self.a) in self.order+pads
                    self.exchange(f,s-self.a)
        E = {min(self.rows[i]) for i in group}
        return E,self.delay_group(group,blocked,E)

    def delay_group(self,group,blocked,E):
        self.sort_column(group,2)
        right = self.a+1
        for i in reversed(group):
            f,s,t = sorted(self.rows[i])
            assert s == self.a+f
            j = min(f,right-1)
            while j in blocked:
                j -= 1
            assert j >= t-self.D
            while t < self.D+j:
                v = t+1
                while v-self.D in blocked:
                    v += 1
                if v > t+1:
                    self.stats['jump'] += 1
                assert self.owner(v) in self.order
                self.exchange(t,v)
                t = v
            right = j
        C = {max(self.rows[i])-self.D for i in group}|blocked
        assert E <= C
        return next(i for i in range(1,self.a+1) if i not in C)

    def triple(self,M):
        self.stats['triple kept'] += 1
        self.board(M)
        self.compress([M])
        blocked = {self.fixed-self.D,max(self.rows[self.x])-self.D}
        E,q = self.adjust(self.regular_shorts(),blocked,[M])
        self.compress([M])
        assert q <= 3 and max(self.rows[M]) >= q
        self.finish_board(q,min(self.rows[M]))

    def two_with_double(self,M):
        self.stats['double kept'] += 1
        self.board(M)
        Q, = self.prefix_shorts()
        for u in range(1,5):
            if self.owner(u) in self.order:
                t = max(max(self.rows[Q]),min(self.rows[M]))
                assert t>u
                self.exchange(t,u)
        assert all(self.owner(u) not in self.order for u in range(1,5))
        q = min(v-self.D for v in self.slots())
        assert q <= 4
        self.finish_board(q,min(self.rows[M]))

    def two_prefix(self):
        self.stats['two prefix'] += 1
        self.board()
        Q, = self.prefix_shorts()
        self.compress([Q])
        q = 1 if self.fixed != self.D+1 else 2
        blocked = self.a+2 in self.rows[self.x] and min(self.rows[self.x]) > 2
        if blocked:
            self.stats['blocked B2'] += 1
            assert {1,2} <= self.rows[Q]
            Q, old = self.x,Q
            self.take(max(self.rows[old]))
            release = next(u for u in self.rows[Q] if u != self.a+2
                           and need((self.rows[Q]-{u})|{self.D+q}) <= self.a)
        else:
            j = 2 if self.a+2 not in self.rows[self.x] else 3
            f = 2 if {1,2} <= self.rows[Q] else max(self.rows[Q])
            assert f >= j
            release = min(self.rows[Q])
            mid, = self.rows[Q]-{f,release}
            self.swap_first(mid,self.a+j)
        assert all(self.owner(t) in self.low for t in (1,2))
        self.finish_board(q,release,complete=blocked)

    def periodic_pair(self):
        # Keep both visits of X. One fixed obstruction in C.
        self.stats['periodic pair'] += 1
        self.board()
        Q, = self.prefix_shorts()
        self.compress([Q])
        group = self.regular_shorts()
        self.to_firsts(group)
        E = {min(self.rows[i]) for i in group}
        q = self.delay_group(group,{self.fixed-self.D},E)
        self.compress([Q])
        k = min(self.rows[self.x])
        free = sorted(set(range(1,self.a+1))-E)
        j = min(v for v in free if v >= q and v != k)
        assert j in self.rows[Q]
        # If j is outside the first two, k is one of those two.
        w = max(self.rows[Q]-set(free[:2])-{j})
        self.swap_first(w,self.a+j)
        release, = self.rows[Q]-{j,self.a+j}
        self.finish_board(q,release)

    def two_triples(self):
        self.stats['two prefix triples'] += 1
        self.board()
        Qs = self.prefix_shorts()
        assert len(Qs) == 2
        self.compress(Qs)
        blocked = {self.fixed-self.D,max(self.rows[self.x])-self.D}
        E,q = self.adjust(self.regular_shorts(),blocked,Qs)
        self.compress(Qs)
        k = (min(self.rows[self.x])-1)%self.a+1
        free = sorted(set(range(1,self.a+1))-E)
        j = min(v for v in free if v >= q and v != k)
        assert j in free[:4] and self.owner(j) in Qs
        reserve = set(free[:3])|{j}
        Q = self.owner(j)
        pads = set.union(*(self.rows[i] for i in Qs))
        if min(self.rows[self.x]) <= self.a:
            # Give Q two spare dates, replace the later by B_j, then the
            # earlier by B_k. The prefix mate to release is B_k.
            required = {j,*sorted(pads-reserve)[-2:]}
            release = self.a+k
        else:
            # Ensure k is on one of the two triples. It is not in E.
            if k not in pads:
                w = max(pads-reserve)
                self.swap_first(w,k)
                pads ^= {w,k}
            spare = max(pads-reserve-{k})
            required = {j,k,spare}
            release = k
        assert len(required)==3
        for u in sorted(required-self.rows[Q]):
            self.exchange(max(self.rows[Q]-required),u)
        if release == k:
            self.swap_first(spare,self.a+j)
        else:
            v,w = sorted(required-{j})
            self.swap_first(w,self.a+j)
            self.swap_first(v,self.a+k)
        assert self.rows[Q] == {j,self.a+j,release}
        self.finish_board(q,release,complete=True)

    def normalize(self):
        if min(self.rows[self.H]) <= self.D:
            self.stats['represented'] += 1
            return
        self.stats['missing'] += 1
        if self.h <= self.D:
            self.stats['trivial'] += 1
            self.exchange(max(self.rows[self.H]),self.h)
            return
        while self.duplicates():
            M = self.duplicates()[0]
            if not self.regular_shorts():
                self.two_with_double(M)
                return
            t = min(max(self.rows[i]) for i in self.regular_shorts())
            if self.inside(M):
                if t-self.D > max(self.rows[M]):
                    self.triple(M)
                    return
                self.stats['triple split'] += 1
            self.exchange(t,min(self.rows[M]))
        x,y = sorted(self.rows[self.x])
        if y <= self.D and y-x == self.a:
            self.periodic_pair()
            return
        if self.m == 2:
            self.two_prefix()
            return
        if max(self.rows[self.x]) <= self.D:
            donor = self.regular_shorts()[0]
            self.take(next(t for t in sorted(self.rows[donor]) if t <= self.D and self.fits(t)))
        self.two_triples()

    def run(self):
        self.normalize()
        if self.x is None:
            return
        assert min(self.rows[self.H]) <= self.D
        x,y = sorted(self.rows[self.x])
        self.rigid = (y-x)%self.a == 0
        # The earlier checker indexes the deficient short row first.
        # Reindex internally and undo the change before verifying the trace.
        i = self.x
        self.rows[0],self.rows[i] = self.rows[i],self.rows[0]
        self.x = 0
        super().run()
        self.rows[0],self.rows[i] = self.rows[i],self.rows[0]


def check(a,rows,d,stats):
    c = Helper(a,rows,d,stats)
    c.run()
    assert c.h is c.x is None
    trace = [s[0] for s in c.trace if s[0] in ('raise','equal')]
    x,y = sorted(rows[0])
    assert len(trace) <= int((y-x)%a != 0) and 'raise' not in trace
    verify_word(rows,c.ds,c.trace)
    stats['transfers '+str(len(trace))] += 1
    stats['cases'] += 1


def build(m,r,rng,mode,actual=False):
    a,b = m+r,2*r
    D,T = 2*a,3*(m+b)
    # Mark the extra prefix slot(s) by Q (prefix triple), M (two firsts),
    # F (three firsts on a long row) or h (a prefix hole).
    excess = 2 if 'F' in mode else len(mode)
    represented = 'H' in mode
    tail = excess == 2
    if tail:
        if actual:
            x,y = rng.choice([(a,D+1),(a+1,D+1),(a+1,D+2)])
        else:
            k = rng.randint(1,a)
            x,y = rng.choice([k,a+k]),D+rng.randint(1,k)
    else:
        x = rng.randint(1,a)
        x,y = rng.choice([(x,x+rng.randint(1,a)),(min(x,a-1),min(x,a-1)+a+1),
                          (a+1,rng.randint(a+2,D)),(x,x+a)])
    rows = [{x,y}]
    free = set(range(1,T+1))-{x,y}
    h = T
    if actual:
        h = y+(a+1 if x <= a and y-x <= a else rng.randint(1,a+1))
        assert need([x,y,h]) == a+1
        if (h<=D) != ('h' in mode):
            return
    elif 'h' in mode:
        h = rng.choice(sorted(free & set(range(1,D+1))))
    free.remove(h)
    def early(z):
        avail = sorted(free & set(range(1,z+1)))
        return rng.choice(avail) if rng.randrange(2) else min(avail)

    extra = []
    for v in mode:
        if v=='Q':
            if len(rows)>=m:
                return
            row = set()
            for _ in range(3):
                if min(free)>a:
                    return
                t = early(a)
                free.remove(t)
                row.add(t)
            rows.append(row)
        if v in 'FM':
            row = set()
            for _ in range(3 if v=='F' else 2):
                t = early(D)
                free.remove(t)
                row.add(t)
            if v=='M':
                ts = sorted(free & set(range(D+1,D+max(row)+1)))
                if not ts:
                    return
                t = rng.choice(ts)
                free.remove(t)
                row.add(t)
            extra.append(row)
    for _ in range(m-len(rows)):
        opts = [i for i in sorted(free) if i<=a and a+i in free and D+i in free]
        if not opts:
            return
        i = rng.choice(opts)
        row = {i,a+i,D+i}
        free -= row
        rows.append(row)
    rows.extend(extra)
    p = b-1-len(extra)
    lows = sorted(t for t in free if t<=D)
    highs = sorted(t for t in free if t>D)
    if len(lows) != p+represented:
        return
    if represented:
        start = lows.pop(rng.randrange(len(lows)))
    else:
        start = highs.pop(rng.randrange(len(highs)))
    if rng.randrange(2):
        special = {start,highs.pop(),highs.pop()}
    else:
        special = {start,*rng.sample(highs,2)}
        highs = sorted(set(highs)-special)
    assert len(highs)==2*p
    rows.extend(set(row) for row in zip(lows,highs[:p],highs[p:]))
    if any(need(row)>D for row in rows[m:]):
        return
    rows.append(special)
    d = max(D+rng.choice([1,1,2,5,T]),need(special))
    if actual and x==a+1 and y==D+2:
        t = max(set(range(1,a+1))-{min(row) for row in rows[1:m]})
        i = next(i for i,row in enumerate(rows) if t in row)
        rows[0] ^= {x,t}
        rows[i] ^= {x,t}
    if not actual and rng.randrange(2):
        word = Calendar(a,m,rows,Counter(),[a]*m+[D]*(b-1)+[d])
        for _ in range(4*len(rows)):
            u,v = rng.sample(range(1,T+1),2)
            i,j = word.owner(u),word.owner(v)
            if i==j or 0 in (i,j):
                continue
            if all(t is None or need(word.rows[t]^{u,v})<=word.ds[t] for t in (i,j)):
                word.exchange(u,v)
        rows = word.rows
    return rows,d


def samples(trials,actual=False):
    stats = Counter()
    rng = Random(83741+actual)
    for _ in range(trials):
        m = rng.choice([2,3,rng.randint(4,11)])
        r = rng.randint(4,9)
        mode = rng.choice(['Q','M','F','QQ','MQ','MM','H','HQ','h','Qh','HM','HQ','Hh'])  # weight HQ twice
        out = build(m,r,rng,mode,actual)
        if not out:
            continue
        rows,d = out
        try:
            check(m+r,rows,d,stats)
        except Exception:
            print('failure',m,r,mode,rows,d)
            raise
    print('tightenings' if actual else 'partial',dict(stats),flush=True)
    return stats



def sharp_examples():
    stats = Counter()
    for m in (2,3,5,9,16):
        for r in (4,5,9):
            a,b = m+r,2*r
            D,T = 2*a,3*(m+b)
            fixed = [{j,a+j,D+j} for j in range(4,m+3)]
            # Any completion with the gap pair fixed would need A_1 on X.
            rows = [{2,a+3}]+fixed
            free = sorted(set(range(1,T+1)).difference(*rows,{D+2}))
            rows.extend(set(free[i::b]) for i in range(b))
            assert need(rows[0]|{D+2}) == a+1
            prev = stats['transfers 1']
            check(a,rows,D+1,stats)
            assert stats['transfers 1'] == prev+1

            # Another failing tightening, but the two residues need
            # not be aligned in a completion with an absent helper first.
            rows = [{1,2}]+fixed
            first = sorted(set(range(1,D+1)).difference(*rows,{a+1}))
            slots = sorted(set(range(D+2,T+1)).difference(*rows))
            rows.extend({f,slots[i],slots[b+i]} for i,f in enumerate(first+[D+1]))
            assert a+3 in rows[m+r]
            rows[m+r] ^= {a+3,a+1}
            assert need(rows[0]|{a+3}) == a+1
            ds = [a]*m+[D]*(b-1)+[D+1]
            c = Calendar(a,m,rows,Counter(),ds)
            c.exchange(a+1,a+3)
            c.take(a+1)
            verify_word(rows,ds,c.trace)
            stats['explicit zero'] += 1
    print('sharp',dict(stats),flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    sharp_examples()
    samples(3500)
    samples(3500,True)
