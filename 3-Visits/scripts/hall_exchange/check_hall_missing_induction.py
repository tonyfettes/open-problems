#!/usr/bin/env python3
"""Monotone repair at D=2a, delta=m with arbitrary long deadlines."""
from collections import Counter
from random import Random

from check_hall_equal_donors import Calendar, need
from check_hall_one_short import order_tail
from check_hall_penultimate import verify_word
from check_hall_saturated import Saturated
from check_hall_saturated_helper import Helper


class Mixed(Helper):
    def __init__(self, a, rows, ds, stats):
        m = 2*a-len(rows)
        assert m >= 2 and a-m >= 1
        assert ds[:m] == [a]*m and min(ds[m:]) >= 2*a
        Calendar.__init__(self,a,m,rows,stats,ds)
        self.D, self.T, self.r = 2*a, 3*self.n, a-m
        assert self.x == 0
        x,y = sorted(rows[0])
        assert ((x <= a and y-x <= a+1) or (x == a+1 and y <= 2*a+1)
                or (1 <= x <= 2*a < y <= 3*a and y-2*a <= (x-1)%a+1))
        self.rigid = (y-x)%a == 0

    def missing(self):
        return [i for i in self.high if min(self.rows[i]) > self.D]

    def pull(self):
        # Keep every represented label represented. With a tail hole,
        # either h decreases or the largest prefix triple endpoint grows.
        while self.h > self.D:
            q = self.h-self.D
            dup = self.duplicates()
            M = max(dup,key=lambda i:max(self.rows[i]))
            v = max(self.rows[M])
            if any(q <= u < self.h for u in self.rows[M]):
                self.stats['release duplicate'] += 1
                self.exchange(min(self.rows[M]),self.h)
                return
            for i in self.high:
                part = [u for u in self.rows[i] if q <= u < self.h]
                if len(part) >= 2:
                    self.stats['pull repeat'] += 1
                    self.exchange(max(part),self.h)
                    break
            else:
                assert q <= self.a
                if v > self.D:
                    self.stats['release double'] += 1
                    self.exchange(min(self.rows[M]),self.h)
                    return
                assert v < q
                Q = next((i for i in self.prefix_shorts() if max(self.rows[i]) > v),None)
                if Q is not None:
                    self.stats['grow via short'] += 1
                    self.exchange(v,max(self.rows[Q]))
                    continue
                for u in range(self.D+1,self.D+v+1):
                    i = self.owner(u)
                    if i in self.low and i != self.x:
                        self.stats['split triple'] += 1
                        self.exchange(u,min(self.rows[M]))
                        break
                    if i in self.high and v < min(self.rows[i]) <= self.D:
                        assert u == sorted(self.rows[i])[1]
                        self.stats['grow via long'] += 1
                        self.exchange(v,min(self.rows[i]))
                        break
                else:
                    raise AssertionError('early tail count')

    def selected(self):
        return sorted(v for i in self.high for v in self.rows[i]
                      if v > self.D and v not in self.frozen)

    def rounds(self, missing):
        self.exchange(self.T,self.h)
        self.frozen = {min(self.rows[i]) for i in missing}
        slots = self.selected()
        b = self.b
        assert len(slots) == 2*b
        order_tail(slots,self.owner,self.exchange,self.stats)
        # Move the missing rows to the right in the two rounds.
        pos = [self.owner(u) for u in slots[:b]]
        at = 0
        for j in range(b):
            if pos[j] not in missing:
                for k in range(j,at,-1):
                    self.exchange(slots[k-1],slots[k])
                    self.exchange(slots[b+k-1],slots[b+k])
                    pos[k-1],pos[k] = pos[k],pos[k-1]
                at += 1
        self.order = pos[:at]
        assert set(self.order) == set(self.high)-set(missing)
        if any(min(self.rows[i]) not in self.frozen for i in missing):
            self.stats['frozen crossed'] += 1

    def arrange(self, triples):
        # Keep B fixed on ordinary shorts. Cover their B indices in A.
        a,D = self.a,self.D
        group = sorted(self.regular_shorts(),key=lambda i:sorted(self.rows[i])[1])
        E = {sorted(self.rows[i])[1]-a for i in group}
        for i in group:
            f,s,_ = sorted(self.rows[i])
            if self.owner(s-a) in self.order+triples:
                self.exchange(f,s-a)
        assert all(self.owner(i) in group+[self.x] for i in E)

        # Delay lasts to the right, skipping frozen dates and X.
        self.sort_column(group,2)
        blocked = self.frozen | self.rows[self.x]
        top = D+a+1
        for i in reversed(group):
            _,s,t = sorted(self.rows[i])
            target = min(s+a,top-1)
            while target in blocked:
                target -= 1
            assert target >= t
            while t < target:
                v = t+1
                while v in blocked:
                    v += 1
                if self.owner(v) not in self.order:
                    self.stats['delay past missing'] += 1
                self.exchange(t,v)
                t = v
            top = t
        slots = self.selected()
        q = slots[0]-D
        assert all(D+i not in slots for i in E)

        # Compress the pool of short prefix triples. Some may still use B.
        while self.order:
            t = max(max(self.rows[i]) for i in triples)
            u = min(min(self.rows[i]) for i in self.order)
            if u >= t:
                break
            self.exchange(t,u)
        free = sorted(set(range(1,a+1))-E)
        W = E|set(free[:len(triples)+1])
        assert q in W-E and len(W) == self.m
        assert all(self.owner(i) not in self.order for i in W)
        return q,free,W

    def narrow_finish(self, triples, q, free):
        # The only rank obstruction has r=1 and both X dates in the prefix.
        assert self.r == 1 and q == free[-2] and not self.rigid
        X = self.rows[self.x]
        assert max(X) <= self.D
        z = self.a+q
        small = sorted(t for t in X if t <= self.a)
        assert len(small) in (1,2)
        if len(small) == 1:
            assert z in X
            if small[0] >= q:
                self.stats['narrow insert'] += 1
                self.take(self.h)
                return
        else:
            assert self.owner(z) in triples
            if small[1] >= q:
                self.stats['narrow B'] += 1
                self.take(z)
                self.exchange(small[0],self.h)
                self.take(self.h)
                return

        # Follow B_j -> A_f until we find a free index above q-1.
        path = [small[0]]
        while path[-1] not in free:
            i = self.owner(self.a+path[-1])
            assert i in self.regular_shorts()
            path.append(min(self.rows[i]))
            assert path[-1] > path[-2]
        assert len(path) >= 2 and path[-1] >= q
        self.stats['chain length'] += len(path)-1
        self.stats['narrow chain '+str(len(small))] += 1
        self.take(path[-1])
        if len(small) == 2:
            self.exchange(small[1],z)
        for v in path[:-1]:
            self.exchange(v,self.h)
        self.take(self.h)

    def release(self, triples, q, free, W):
        a = self.a
        j = next((i for i in free if i >= q and a+i not in self.rows[self.x]),a+1)
        f = max(i for i in free if self.owner(i) in self.order+triples)
        if f < j:
            return None,True
        if self.owner(f) in self.order:
            assert all(max(self.rows[i]) <= a for i in triples)
            v = max(max(self.rows[i]) for i in triples)
            assert v not in W
            self.swap_first(v,f)
        R = self.owner(f)
        z = a+j
        K = self.owner(z)
        if K == R:
            self.stats['already paired'] += 1
        elif K in triples:
            # Look for a retained first that can reach this B.
            if max(u for u in self.rows[K] if u <= a) >= j:
                self.stats['other paired'] += 1
                R = K
                f = max(u for u in self.rows[R] if u <= a)
            else:
                assert z == max(self.rows[K])
                self.stats['borrow B'] += 1
                self.exchange(max(self.rows[R]-{f}),z)
        else:
            assert K in self.order
            latest = max(max(self.rows[i]) for i in triples)
            assert latest < z
            if max(self.rows[R]) <= a and latest > a:
                self.stats['borrow last'] += 1
                self.exchange(max(self.rows[R]-{f}),latest)
            if max(self.rows[R]) > a:
                self.stats['replace B'] += 1
                self.swap_first(max(self.rows[R]),z)
            else:
                # All triples are in A. Any two dates on them can swap.
                pool = set.union(*(self.rows[i] for i in triples))
                spare = pool-W-{f}
                if not spare:
                    assert len(triples) == 1
                    i,s,w = sorted(pool)
                    assert {i,s} <= W and w == f
                    if j <= s:
                        self.stats['keep two'] += 1
                        f = s
                        spare = {w}
                    else:
                        self.stats['exceptional finish'] += 1
                        assert a+s in self.rows[self.x] and not self.rigid
                        rest, = self.rows[self.x]-{a+s}
                        self.take(w)
                        return rest,True
                v = max(spare)
                if self.owner(v) != R:
                    self.exchange(max(self.rows[R]-{f}),v)
                self.swap_first(v,z)
        assert f >= j >= q and {f,z} <= self.rows[R]
        u, = self.rows[R]-{f,z}
        return u,False

    def reduce(self, missing):
        if self.h <= self.D:
            self.stats['early hole'] += 1
        elif self.duplicates():
            self.pull()
        else:
            triples = self.prefix_shorts()
            assert len(triples) == len(missing)+(max(self.rows[self.x])>self.D)
            self.rounds(missing)
            q,free,W = self.arrange(triples)
            release,direct = self.release(triples,q,free,W)
            assert all(self.owner(i) not in self.order for i in W)
            self.rematch()
            for u in reversed(self.selected()):
                self.exchange(u,self.h)
            assert self.h == self.D+q
            if release is None:
                self.narrow_finish(triples,q,free)
                return
            self.exchange(release,self.h)
            if direct:
                self.take(self.h)
                return
        assert self.h <= self.D
        self.exchange(max(self.rows[missing[0]]),self.h)

    def run(self):
        missing = self.missing()
        self.stats['initial '+str(len(missing))] += 1
        while missing:
            self.reduce(missing)
            if self.x is None:
                return
            assert self.x == 0 and self.missing() == missing[1:]
            self.stats['reduced'] += 1
            missing = missing[1:]
        Saturated.run(self)


def check(a,rows,ds,stats):
    c = Mixed(a,rows,ds,stats)
    c.run()
    assert c.h is c.x is None
    trace = [s[0] for s in c.trace if s[0] in ('raise','equal')]
    x,y = sorted(rows[0])
    assert len(trace) <= int((y-x)%a != 0) and 'raise' not in trace
    verify_word(rows,c.ds,c.trace)
    stats['transfers '+str(len(trace))] += 1
    stats['cases'] += 1


def generate(m,r,rng,tight=False):
    a,b = m+r,2*r
    D,T = 2*a,3*(m+b)
    t = rng.choice([1,2,rng.randint(1,b)])
    k = rng.randint(1,a)
    if tight:
        x,y = rng.choice([(k,k+a),(k,k+rng.randint(1,a)),
                          (min(k,a-1),min(k,a-1)+a+1),
                          (a+1,rng.randint(a+2,D+1)),(a,D+1)])
        h = y+(a+1 if x <= a and y-x <= a else rng.randint(1,a+1))
        assert need({x,y,h}) == a+1
    else:
        x,y = rng.choice([(k,k+a),(k,k+rng.randint(1,a)),
                          (min(k,a-1),min(k,a-1)+a+1),
                          (a+1,rng.randint(a+2,D)),(rng.choice([k,k+a]),D+rng.randint(1,k))])
        h = rng.choice([T,T,rng.randint(D+1,3*a),rng.randint(1,T)])
    if h in (x,y):
        return
    excess = t+int(y>D)-int(h<=D)
    Q = min(m-1,excess)
    if rng.randrange(3)==0:
        Q = rng.randint(0,Q)
    extra = excess-Q
    w = rng.randint(0,extra//2)
    u = extra-2*w
    if w+u > b-t:
        return
    rows = [{x,y}]
    avail = set(range(1,T+1))-{x,y,h}
    def draw(options):
        if not options:
            raise ValueError
        v = rng.choice(sorted(options))
        avail.remove(v)
        return v
    A = set(range(1,a+1))
    B = set(range(a+1,D+1))
    tail = set(range(D+1,T+1))
    try:
        for _ in range(m-1-Q):
            # Occasionally displace a first or a last from its phase.
            j = draw({i for i in A&avail if i+a in avail and i+D in avail})
            avail.add(j)
            f = draw([i for i in A&avail if i>=j]) if rng.randrange(4)==0 else draw([j])
            s = draw([a+j])
            l = draw([i for i in avail&tail if i<=D+j]) if rng.randrange(3)==0 else draw([D+j])
            rows.append({f,s,l})
        # Give each prefix triple a largest A and an early B if needed.
        if Q:
            first = sorted(avail&A)[-Q:]
            if len(first) != Q:
                return
            avail.difference_update(first)
            late = max(0,2*Q-len(avail&A))
            if rng.randrange(2):
                late = rng.randint(late,min(2*Q,len(avail&B)))
            bs = sorted(avail&B)[:late]
            if len(bs) < late:
                return
            avail.difference_update(bs)
            for i,f in enumerate(first):
                row = {f}
                for j in (i,i+Q):
                    row.add(bs[j] if j < late else draw(avail&A))
                if need(row)>a:
                    return
                rows.append(row)
        for k in [3]*w+[2]*u+[1]*(b-t-w-u)+[0]*t:
            row = {draw(avail&(A|B)) for _ in range(k)}
            row.update(draw(avail&tail) for _ in range(3-k))
            rows.append(row)
    except ValueError:
        return
    assert not avail
    ds = [a]*m+[max(D+rng.choice([0,0,0,1,T]),need(row)) for row in rows[m:]]
    if rng.randrange(2):
        # Mix visits without changing the deficient pair or a tightening hole.
        c = Calendar(a,m,rows,Counter(),ds)
        for _ in range(3*len(rows)):
            v,z = rng.sample(range(1,T+1),2)
            i,j = c.owner(v),c.owner(z)
            if i==j or 0 in (i,j) or (tight and h in (v,z)):
                continue
            if all(k is None or need(c.rows[k]^{v,z})<=ds[k] for k in (i,j)):
                c.exchange(v,z)
        rows = c.rows
    return a,rows,ds


def samples(trials,tight):
    rng = Random(35184+tight)
    stats = Counter()
    for _ in range(trials):
        r = rng.choice([1,1,2,3,rng.randint(4,9)])
        m = rng.choice([2,3,4,rng.randint(5,13)])
        out = generate(m,r,rng,tight)
        if out:
            try:
                check(*out,stats)
            except Exception:
                print('failure',out,flush=True)
                raise
    print('tightenings' if tight else 'partial',dict(stats),flush=True)


def exhaustive():
    # All allowed date patterns at m=2,r=1, modulo long label exchange.
    # For each long triple take its least admissible deadline >= D.
    from itertools import combinations
    stats = Counter()
    days = set(range(1,13))
    for x,y in combinations(range(1,10),2):
        if y<=6:
            if not ((x<=3 and y-x<=4) or x==4):
                continue
        elif x>6 or (x-1)%3+1 < y-6:
            continue
        for short in combinations(sorted(days-{x,y}),3):
            if need(short)>3:
                continue
            rest = days-{x,y}-set(short)
            for h in sorted(rest):
                u = min(rest-{h})
                for v,w in combinations(sorted(rest-{h,u}),2):
                    L = {u,v,w}
                    R = rest-{h}-L
                    check(3,[{x,y},set(short),L,R],
                          [3,3,max(6,need(L)),max(6,need(R))],stats)
    print('small exhaustive',dict(stats),flush=True)


def regressions():
    stats = Counter()
    # First three cases have a hole in C and a long triple on 1,2,3.
    # Each remaining long label occurs at most once in [h-D,h).
    for tag,a,h,shorts,starts in [
        ('split triple',6,16,[{4,5},{6,7,13}],[{14},{15}]),
        ('grow via short',6,16,[{4,13},{5,6,11}],[{14},{15}]),
        ('grow via long',8,21,[{5,6},{7,12,20},{8,10,18}],[{4,17},{19},{22}]),
        ('narrow chain 2',5,18,[{2,3},{4,7,12},{5,8,13},{1,6,9}],[{10,14,15},{11,16,17}]),
    ]:
        m = len(shorts)
        T = 3*(2*a-m)
        longs = [] if tag.startswith('narrow') else [{1,2,3}]
        avail = sorted(set(range(1,T+1)).difference(*shorts,*longs,*starts,{h}))
        longs.extend(starts+[{v} for v in avail if v<=2*a])
        tail = iter(v for v in avail if v>2*a)
        for row in longs:
            while len(row)<3:
                row.add(next(tail))
        assert next(tail,None) is None and len(longs) == 2*(a-m)
        before = stats[tag]
        check(a,shorts+longs,[a]*m+[max(2*a,need(row)) for row in longs],stats)
        assert stats[tag]>before
    print('regressions',dict(stats),flush=True)


def narrow_paths():
    stats = Counter()
    for a in [6,7,8,9,10,11,16,32,64]:
        D = 2*a
        rows = [{2,3},{1,a+1,D-1}]
        rows.extend({j+2,a+j,D+j} for j in range(2,a-1))
        rows.extend([{D,3*a-1,3*a},{D+1,3*a+1,3*a+2}])
        before = stats['chain length']
        check(a,rows,[a]*(a-1)+[D,D+1],stats)
        assert stats['chain length'] == before+a//2-1
    print('narrow paths',dict(stats),flush=True)


def full_depth():
    stats = Counter()
    for r in [1,2,3,4,5,6,8,10,12]:
        b = 2*r
        m = b+1
        a,D = 3*r+1,6*r+2
        rows = [{a,D}]
        for i in range(1,a,3):
            rows.extend([{i,a+i,a+i+1},{i+1,i+2,a+i+2}])
        rows.extend({D+i,D+i+b,D+i+2*b} for i in range(1,b+1))
        ds = [a]*m+[D+i for i in range(1,b+1)]
        before = stats['reduced']
        check(a,rows,ds,stats)
        assert stats['reduced'] == before+b
    print('full depth',dict(stats),flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    exhaustive()
    regressions()
    narrow_paths()
    full_depth()
    samples(4000,False)
    samples(4000,True)
