#!/usr/bin/env python3
"""Retain the initial short pair when 2m+b < 2a and n >= a."""
from collections import Counter
from itertools import combinations
from random import Random

from check_hall_equal_donors import Calendar, need
from check_hall_missing_induction import Mixed
from check_hall_one_short import order_tail
from check_hall_penultimate import verify_word


class Slack(Mixed):
    def __init__(self, a, rows, ds, stats):
        m = ds.count(a)
        Calendar.__init__(self,a,m,rows,stats,ds)
        self.r = a-m
        self.s = 2*self.r-self.b
        self.D = 2*a
        assert self.x == 0 and 1 <= self.s <= self.r and m >= 1
        assert ds[:m] == [a]*m and min(ds[m:]) >= self.D
        x,y = sorted(rows[0])
        assert ((x <= a and y-x <= a+1) or (x == a+1 and y <= self.D+1)
                or (1 <= x <= self.D < y <= 3*a and y-self.D <= (x-1)%a+1))
        self.delta = int(y>self.D)
        # Last day available to the tail ordering. At n=a, X may hold day 3a.
        self.T = 3*self.n-int(3*self.n == y)

    def prefix_hole(self, missing):
        if self.h <= self.D:
            return
        if self.duplicates():
            self.pull()
            return
        triples = self.prefix_shorts()
        assert len(triples) == self.s+self.delta+len(missing)
        if self.T < 3*self.n:
            self.stats['last on X'] += 1
        elif self.owner(self.T) in self.low:
            self.stats['short terminal'] += 1
        self.rounds(missing)
        q,free,W = self.arrange(triples)
        if self.h != self.T:
            self.stats['terminal moved'] += 1
        assert max(self.selected()) < self.h
        # The omitted count drops by s. Keep only Q+1-s extra indices.
        W -= set(free[len(triples)+1-self.s:len(triples)+1])
        assert q in W and len(W) == self.m-self.s
        release,direct = self.release(triples,q,free,W)
        assert release is not None and not direct
        assert all(self.owner(v) in self.low for v in W)
        self.rematch()
        for v in reversed(self.selected()):
            self.exchange(v,self.h)
        assert self.h == self.D+q
        self.exchange(release,self.h)
        self.stats['tail shift'] += 1

    def terminal_rounds(self):
        # A row can have a pair, a singleton, or no tail visit.
        pairs = [i for i in self.high if sorted(self.rows[i])[1]>self.D]
        slots = sorted(v for i in pairs for v in self.rows[i] if v>self.D)
        order_tail(slots,self.owner,self.exchange,self.stats)
        self.order = [self.owner(v) for v in slots[:len(pairs)]]
        tail = sorted(v for i in self.high for v in self.rows[i] if v>self.D)
        # Bubble singletons left over pair lasts until the first round is full.
        is_last = set(slots[len(pairs):])
        while True:
            inv = next(((v,w) for v,w in zip(tail,tail[1:])
                        if v in is_last and self.owner(w) not in pairs),None)
            if inv is None:
                break
            v,w = inv
            self.exchange(v,w)
            is_last ^= {v,w}
            self.stats['single left'] += 1
        if self.duplicates():
            self.stats['terminal duplicates'] += 1
            assert not self.regular_shorts()

    def align(self, group, keep_a):
        a,D = self.a,self.D
        if keep_a:
            # X has no B visit. Later targets are already settled.
            for i in sorted(group,key=lambda i:min(self.rows[i]),reverse=True):
                f,v,_ = sorted(self.rows[i])
                if self.owner(a+f) in self.order:
                    self.swap_first(v,a+f)
                else:
                    self.exchange(v,a+f)
        else:
            for i in sorted(group,key=lambda i:sorted(self.rows[i])[1]):
                f,s,_ = sorted(self.rows[i])
                if self.owner(s-a) not in group+[self.x]:
                    self.exchange(f,s-a)
        group.sort(key=lambda i:sorted(self.rows[i])[1])
        E = {sorted(self.rows[i])[1]-a for i in group}
        assert all(self.owner(i) in group+[self.x] for i in E)
        fixed = max(self.rows[self.x])-D if self.delta else None
        self.delay_lasts(group,fixed)
        L = {max(self.rows[i])-D for i in group+[self.x] if max(self.rows[i])>D}
        assert E <= L and len(L)==len(E)+self.delta
        return E

    def expose(self, v):
        # Send the dummy position (hole) to v. Only a row's latest
        # prefix visit has to reach its first tail date.
        pos = []
        for i in self.high:
            prefix = sorted(u for u in self.rows[i] if u<=self.D)
            tail = self.rows[i]-set(prefix)
            bound = min(tail)-self.ds[i] if tail else 0
            pos.extend((0,u) for u in prefix[:-1])
            pos.append((max(0,bound),prefix[-1]))
        pos.sort()
        bounds,at = map(list,zip(*pos))
        assert v in at or v == self.h
        desired = sorted((set(at)|{self.h})-{v})
        assert all(d>=b for d,b in zip(desired,bounds))
        at.append(self.h)
        for i in reversed(range(len(pos))):
            j = at.index(desired[i])
            if self.owner(at[i]) != self.owner(at[j]):
                self.exchange(at[i],at[j])
            at[i],at[j] = at[j],at[i]
        assert self.h == v

    def finish(self):
        a,D = self.a,self.D
        x,y = sorted(self.rows[self.x])
        if self.fits(self.h):
            self.stats['immediate'] += 1
            self.take(self.h)
            return
        while self.duplicates() and self.regular_shorts():
            old = len(self.prefix_shorts())
            self.exchange(max(self.rows[self.regular_shorts()[0]]),self.h)
            self.pull()
            assert len(self.prefix_shorts()) > old
            self.stats['extra short'] += 1
        self.terminal_rounds()
        group = self.regular_shorts()
        triples = self.prefix_shorts()
        Q = len(triples)
        assert Q == min(self.m-1,self.s-1+self.delta)
        E = self.align(group,y<=a or (x<=a and y>D))
        I = sorted(set(range(1,a+1))-E)
        A = [i for i in I if self.owner(i) not in group+[self.x]]
        B = [a+i for i in I if a+i not in self.rows[self.x]]
        if y>D:
            z = a+x if x<=a else x-a
        elif y<=a:
            z = a+y
        elif x>a:
            z = A[0]
        else:
            assert y == a+x+1
            z = next(v for v in B+A if self.fits(v))
        assert z in A+B and self.fits(z)

        # Collect the earliest 3Q available slots, treating the hole as free.
        pool = set().union(*(self.rows[i] for i in triples))
        while pool:
            v = max(pool)
            u = min(set(A+B)-pool)
            if v<u:
                break
            self.exchange(v,u)
            pool ^= {v,u}
        assert pool == set((A+B)[:3*Q])
        if z not in pool:
            self.expose(z)
        else:
            # Free z by replacing it with the next unused prefix day.
            w = (A+B)[3*Q]
            self.expose(w)
            if w>a:
                anchors = set(sorted(set(A)-{z})[-Q:])
                assert anchors <= pool and min(anchors)>=w-a
                for i in triples:
                    if self.rows[i]&anchors:
                        continue
                    j = next(j for j in triples if len(self.rows[j]&anchors)>=2)
                    self.exchange(min(self.rows[j]&anchors),max(self.rows[i]))
                    self.stats['spread anchors'] += 1
                self.stats['extra B'] += 1
            else:
                self.stats['extra A'] += 1
            self.exchange(z,self.h)
        assert self.h == z
        self.take(z)

    def run(self):
        missing = self.missing()
        while True:
            self.prefix_hole(missing)
            assert self.h <= self.D
            if not missing:
                break
            self.exchange(max(self.rows[missing[0]]),self.h)
            missing = missing[1:]
            assert missing == self.missing()
            self.stats['reduced'] += 1
        self.finish()


def check(a,rows,ds,stats):
    c = Slack(a,rows,ds,stats)
    c.run()
    assert c.h is c.x is None and rows[0] < c.rows[0]
    assert all(step[0] in ('swap','hole') for step in c.trace[:-1])
    assert c.trace[-1][0] == 'finish'
    verify_word(rows,ds,c.trace)
    stats['cases'] += 1
    stats['s=1' if c.s==1 else 's>1'] += 1
    if c.s == 1 and min(ds[c.m:]) == c.D:
        stats['minimum exact'] += 1
        if c.m>=2 and c.n>a:
            stats['minimum exact interior'] += 1


def exhaustive(m,r,s):
    a,b = m+r,2*r-s
    D,T = 2*a,3*(m+b)
    days = set(range(1,T+1))
    stats = Counter()

    def extend(rows,free):
        if len(rows) == m+b:
            ds = [a]*m+[max(D,need(row)) for row in rows[m:]]
            try:
                check(a,rows,ds,stats)
            except Exception:
                print('failed',a,rows,ds,flush=True)
                raise
            return
        for tr in combinations(sorted(free),3):
            if len(rows) < m and need(tr)>a:
                continue
            if len(rows) not in (1,m) and tr<=tuple(sorted(rows[-1])):
                continue
            extend(rows+[set(tr)],free-set(tr))

    for x,y in combinations(range(1,3*a+1),2):
        if y<=D:
            if not ((x<=a and y-x<=a+1) or x==a+1):
                continue
        elif x>D or (x-1)%a+1 < y-D:
            continue
        extend([{x,y}],days-{x,y})
    print('exhaustive',m,r,s,dict(stats),flush=True)


def build(m,r,s,rng,tight):
    a,b = m+r,2*r-s
    D,T = 2*a,3*(m+b)
    i = rng.randint(1,a)
    pair = [(i,i+rng.randint(1,a)),(i,a+i),
            (min(i,a-1),min(i,a-1)+a+1),(a+1,rng.randint(a+2,D+1))]
    if tight:
        x,y = rng.choice(pair)
        h = y+(a+1 if x<=a and y-x<=a else rng.randint(1,a+1))
        if h>T:
            return
        assert need({x,y,h}) == a+1
    else:
        x,y = rng.choice(pair+[(i,D+rng.randint(1,i)),(a+i,D+rng.randint(1,i))])
        h = rng.choice([T,rng.randint(1,D),rng.randint(D+1,3*a)])
        if h in (x,y):
            return
    free = set(range(1,T+1))-{x,y,h}
    possible = [j for j in range(1,a+1) if {j,a+j,D+j}<=free]
    if len(possible)<m-1:
        return
    rows = [{x,y}]
    for j in rng.sample(possible,m-1):
        row = {j,a+j,D+j}
        rows.append(row)
        free -= row
    # Turn some ordinary rows into prefix triples. Try several missing counts.
    t = rng.choice([0,1,rng.randint(0,b)])
    surplus = s+t+int(y>D)-int(h<=D)
    Q = min(surplus,m-1)
    if rng.randrange(3)==0:
        Q = rng.randint(0,Q)
    for row in rows[1:Q+1]:
        v = rng.choice(sorted(u for u in free if u<=D))
        w = max(row)
        row ^= {v,w}
        free ^= {v,w}
    prefix = sorted(u for u in free if u<=D)
    tail = sorted(free-set(prefix))
    count = max(b-t,(len(prefix)+2)//3)
    assert count<=b and count<=len(prefix)
    rng.shuffle(prefix)
    rng.shuffle(tail)
    for j in range(b):
        row = set(prefix[j::count]) if j<count else set()
        row.update(tail.pop() for _ in range(3-len(row)))
        rows.append(row)
    assert not tail
    # Randomize before selecting the long deadlines. Keep every short legal.
    if rng.randrange(2):
        c = Calendar(a,m,rows,Counter(),[a]*m+[T]*b)
        for _ in range(3*len(rows)):
            v,w = rng.sample(range(1,T+1),2)
            i,j = c.owner(v),c.owner(w)
            if i==j or 0 in (i,j) or (tight and h in (v,w)):
                continue
            if all(k is None or k>=m or need(c.rows[k]^{v,w})<=a for k in (i,j)):
                c.exchange(v,w)
        rows = c.rows
    ds = [a]*m+[max(D+rng.choice([0,0,0,1,T]),need(row)) for row in rows[m:]]
    return a,rows,ds


def samples(trials,tight):
    stats = Counter()
    rng = Random(648921+tight)
    for _ in range(trials):
        m = rng.choice([1,2,3,rng.randint(4,14),rng.randint(4,14)])
        r = rng.randint(1,10)
        s = rng.choice([1,1,r,rng.randint(1,r)])
        out = build(m,r,s,rng,tight)
        if out:
            try:
                check(*out,stats)
            except Exception:
                print('failure',m,r,s,out,flush=True)
                raise
    print('tightenings' if tight else 'partial',dict(stats),flush=True)


def targeted():
    stats = Counter()
    sizes = (1,2,3,4,5,6,8,10,12)
    for r in sizes:
        # Every long row is initially missing. The short triples cover [1,D].
        for s in sorted({1,(r+1)//2,r}):
            b,m,a = 2*r-s,2*r+1,3*r+1
            D = 2*a
            rows = [{a,D}]
            for i in range(1,a,3):
                rows.extend([{i,a+i,a+i+1},{i+1,i+2,a+i+2}])
            rows.extend({D+i,D+i+b,D+i+2*b} for i in range(1,b+1))
            before = stats['reduced']
            check(a,rows,[a]*m+[D+i for i in range(1,b+1)],stats)
            assert stats['reduced'] == before+b

        # n=a. Concentrate two of the largest A dates on every other triple.
        a,m = 2*r+1,r+1
        D = 2*a
        rows = [{1,D+1}]+[{i+1,r+1+i,a+i} for i in range(1,r+1)]
        for i in range(1,r,2):
            pair = {i+2,r+1+i}
            rows[i] ^= pair
            rows[i+1] ^= pair
        rows.extend({a+r+1+i,D+i+1,D+r+i+1} for i in range(1,r+1))
        before = stats['spread anchors']
        check(a,rows,[a]*m+[D]*r,stats)
        assert stats['spread anchors'] == before+r//2

        if r>=2:
            # m=1, s=r-1. Every singleton lies past both pair lasts.
            a,D = r+1,2*r+2
            rows = [{1,D+1},{2,D+2,D+4},{3,D+3,D+5}]
            rows.extend({2*i+2,2*i+3,D+i+5} for i in range(1,r))
            before = stats['single left']
            check(a,rows,[a]+[max(D,need(row)) for row in rows[1:]],stats)
            assert stats['single left'] == before+2*(r-1)
    print('targeted',dict(stats),flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    targeted()
    for m,r,s in [(1,1,1),(2,1,1),(3,1,1),(1,2,2),(2,2,2),(1,2,1)]:
        exhaustive(m,r,s)
    samples(3600,False)
    samples(3600,True)
