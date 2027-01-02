#!/usr/bin/env python3
"""One short row, D=2a, n>D. Check the reduction and conditional exits."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

from check_hall_equal_donors import Calendar, need
from check_hall_penultimate import verify_word


def interval(pair,d):
    x,y = sorted(pair)
    if x>d:
        assert y-x<=d
        return x-d,d
    if y-x>d:
        return y-d,x+d
    return 1,y+d


def match(bounds,days):
    # All positions must be filled. None is a certificate of failure
    # only for these fixed pairs and these remaining positions.
    pending = set(bounds)
    assert len(pending)==len(days)
    want = {}
    for u in sorted(days):
        i = min((i for i in pending if bounds[i][0]<=u),
                key=lambda i:(bounds[i][1],i),default=None)
        if i is None or bounds[i][1]<u:
            return None
        want[i] = u
        pending.remove(i)
    return want


class Floor(Calendar):
    def __init__(self,a,rows,ds,stats):
        super().__init__(a,1,rows,stats,ds)
        self.D = D = 2*a
        self.k = self.n+1-D
        self.T = 3*self.n
        assert self.k>=2 and a>=5 and self.x==0
        assert ds[0]==a and min(ds[1:])>=D
        x,y = sorted(rows[0])
        assert (x<=a and y-x<=a+1 or x==a+1 and y<=D+1
                or (x,y)==(a,D+2))
        assert y<self.h<=y+a+1
        assert sum(Fraction(1,d) for d in ds)<=1
        self.delta = int(y>D)
        self.t0 = self.counts()[0]

    def counts(self):
        D = self.D
        counts = Counter(sum(u<=D for u in self.rows[i]) for i in self.high)
        t,u,w = counts[0],counts[2],counts[3]
        assert t==self.k+u+2*w+int(self.h<=D)-self.delta
        return t,u,w

    def prefix_finish(self):
        # Called for a pair in the prefix, or a late pair, with prefix hole.
        x,y = sorted(self.rows[0])
        a,D = self.a,self.D
        assert self.h<=D and (y<=D or x==a+1 or self.fits(self.h))
        if not self.fits(self.h):
            z = next(z for z in range(1,D+1) if self.fits(z))
            if self.h>z:
                self.exchange(z,self.h)
            else:
                assert y<=D and y-x==a+1 and self.h<x
                self.take(z)
                self.exchange(y,self.h)
        self.take(self.h)

    def borrow(self,M,f,s):
        # Substitute f for y, free s, then return the original loan z.
        x,y = sorted(self.rows[0])
        z = next(v for v in range(1,self.D+1)
                 if v!=self.h and self.owner(v)!=M and self.fits(v)
                 and need({x,f,v})<=self.a)
        self.take(z)
        self.exchange(y,f)
        if s is not None:
            self.exchange(s,self.h)
        self.exchange(z,self.h)
        self.take(self.h)

    def tail_pair_prefix_hole(self):
        # Here X=(a,D+l), the hole is early, and every represented long
        # has just one prefix visit. The density bound supplies a helper.
        a,D = self.a,self.D
        x,y = sorted(self.rows[0])
        assert self.h<=D and x==a and y>D
        reps = [i for i in self.high if min(self.rows[i])<=D]
        assert len(reps)==D-2
        i = max(reps,key=lambda i:self.ds[i])
        assert self.ds[i]>=D+1
        if self.ds[i]>=y:
            self.stats['long helper'] += 1
            self.borrow(i,min(self.rows[i]),None)
            return
        assert y==D+2
        J = self.owner(D+1)
        if J in reps and self.ds[J]==D+1:
            self.stats['leading helper'] += 1
            self.borrow(J,min(self.rows[J]),None)
            return
        assert J!=i and (self.ds[J]==D if J in reps else self.ds[J]>=D+2)
        if min(self.rows[J])==1:
            self.exchange(1,self.h)
        self.stats['unit helper' if J in reps else 'missing helper'] += 1
        z = next(v for v in range(a+2,D+1) if self.owner(v) not in (i,J,None))
        self.take(z)
        self.exchange(y,D+1)
        self.exchange(D+1,min(self.rows[i]))
        self.exchange(z,self.h)
        self.take(self.h)

    def reduce(self):
        a,D = self.a,self.D
        x,y = sorted(self.rows[0])
        triples = [i for i in self.high if max(self.rows[i])<=D]
        doubles = [i for i in self.high if len([u for u in self.rows[i] if u<=D])==2]
        if self.h>D and triples:
            i = triples[0]
            f,s,v = sorted(self.rows[i])
            if v+D<self.h or y>D and x==a:
                self.stats['borrow triple'] += 1
                self.borrow(i,f,s)
                return
            self.exchange(f,self.h)
        elif self.h>D and doubles:
            self.exchange(min(self.rows[doubles.pop()]),self.h)
            self.stats['double to hole'] += 1
        if self.h<=D:
            if y<=D or x==a+1 or self.fits(self.h):
                self.stats['prefix'] += 1
                self.prefix_finish()
                return
            if doubles or triples:
                i = (doubles+triples)[0]
                self.stats['borrow prefix'] += 1
                self.borrow(i,min(self.rows[i]),None)
                return
            self.tail_pair_prefix_hole()
            return
        t,u,w = self.counts()
        assert u==w==0 and self.k-1<=t<=self.k and self.t0<=self.k

    def fixed(self,picks=None):
        # Reserve two tail dates per long row. The default frees its first.
        at,bounds = {},{}
        for i in self.high:
            u = min(self.rows[i]) if not picks else picks.get(i,min(self.rows[i]))
            pair = self.rows[i]-{u}
            assert u in self.rows[i] and min(pair)>self.D
            at[i],bounds[i] = u,interval(pair,self.ds[i])
        return at,bounds

    def candidates(self,at,bounds):
        D,a = self.D,self.a
        x,y = sorted(self.rows[0])
        free = set(at.values())|{self.h,x,y}
        assert set(range(1,D+1))<=free
        if self.delta:
            offsets = [y-D]
        else:
            offsets = [0]+[q for q in range(1,a+1) if D+q in free]
        for q in offsets:
            short = {q,a+q,D+q} if q else {1,2,3}
            want = match(bounds,free-short)
            if want is not None:
                return short,want
        return None

    def rematch(self,at,want,bounds):
        # Slot path first. Then split each alternating cycle at a chord.
        def swap(i,j):
            self.exchange(at[i],at[j])
            at[i],at[j] = at[j],at[i]

        def cycle(seq):
            # Each job wants the next current slot in cyclic order.
            j = min(range(len(seq)),key=lambda k:at[seq[k]])
            seq = seq[j:]+seq[:j]
            i,k = seq[0],seq[-1]
            if len(seq)==2:
                swap(i,k)
            elif at[seq[1]]>at[k]:
                swap(i,k)
                cycle(seq[:-1])
            else:
                cycle(seq[1:])
                swap(i,k)

        assert set(at)==set(want)
        while self.h in want.values():
            i = next(i for i in want if want[i]==self.h)
            at[i],old = self.h,at[i]
            self.exchange(old,self.h)
        assert set(at.values())==set(want.values())
        while at!=want:
            i = next(i for i in at if at[i]!=want[i])
            owners = {v:j for j,v in at.items()}
            seq = [i]
            while owners[want[seq[-1]]]!=i:
                seq.append(owners[want[seq[-1]]])
            cycle(seq)
        assert all(bounds[i][0]<=at[i]<=bounds[i][1] for i in at)

    def shift_to_goal(self,at,short,want):
        # Follow the alternating path starting at the actual hole.
        while self.h in want.values():
            i = next(i for i in want if want[i]==self.h)
            v = at[i]
            at[i] = self.h
            self.exchange(v,self.h)
            if self.h<=self.D:
                break
        assert self.h<=self.D or self.h in short

    def compress(self,at):
        while self.rows[0]!={1,2,3}:
            u = min({1,2,3}-self.rows[0])
            v = max(self.rows[0])
            i = self.owner(u)
            assert i in at
            self.exchange(u,v)
            at[i] = v

    def augment(self,at,want):
        while True:
            i = next(i for i in want if want[i]==self.h)
            if i==self.x:
                self.take(self.h)
                return
            v = at[i]
            at[i] = self.h
            self.exchange(v,self.h)

    def lift(self,at,bounds,short,want,pivot=None):
        D,a = self.D,self.a
        if self.delta:
            # The tail date remains fixed. Compress the two prefix dates.
            z = next(u for u in range(1,D+1) if u!=self.h and self.fits(u))
            self.take(z)
            assert sum(min(self.rows[i])>D for i in self.high)==self.k
            q = max(short)-D
            for u in (a+q,q):
                if u not in self.rows[0]:
                    v = next(v for v in self.rows[0] if (u<=a)==(v<=a) and v<=D)
                    if u!=self.h:
                        at[self.owner(u)] = v
                    self.exchange(v,u)
            assert self.rows[0]==short
            self.augment(at,want)
            return
        if not pivot:
            self.shift_to_goal(at,short,want)
            if self.h<=D:
                self.stats['chart prefix'] += 1
                self.prefix_finish()
                return
        donors = [v for v in range(1,D+1) if self.fits(v) and self.owner(v)!=pivot]
        z = next((v for v in donors if want[self.owner(v)]<=D),None)
        if z is None:
            assert pivot is None and len(donors)>=a
            v = next(v for v in donors if want[self.owner(v)]>self.h)
            self.exchange(v,self.h)
            self.prefix_finish()
            return
        self.stats['compressed'] += 1
        Y = self.owner(z)
        self.take(z)
        del at[Y]
        self.compress(at)
        w = want.pop(Y)
        tail = max(short)
        back = (short-{tail})|{w}
        undo = []
        while back!={1,2,3}:
            u,v = min({1,2,3}-back),max(back)
            i = next(i for i in want if want[i]==u)
            want[i] = v
            undo.append((v,u))
            back ^= {u,v}
        self.rematch(at,want,bounds)
        if pivot:
            self.exchange(tail,self.h)
        assert self.h==tail
        for v,u in reversed(undo):
            self.exchange(v,u)
        self.exchange(w,self.h)
        self.take(self.h)

    def test_chart(self,picks=None):
        at,bounds = self.fixed(picks)
        result = self.candidates(at,bounds)
        if result is None:
            return False
        self.stats['chart '+str(self.delta)] += 1
        self.lift(at,bounds,*result)
        return True

    def retreat(self):
        # At a tail hole, prefer a prefix release, then the earliest move.
        while self.h>self.D:
            v = next((u for u in range(1,self.h) if self.owner(u)!=0
                      and need((self.rows[self.owner(u)]-{u})|{self.h})<=self.ds[self.owner(u)]),None)
            if v is None:
                return
            self.exchange(v,self.h)
            self.stats['retreat'] += 1

    def pivot(self):
        # Reassign all represented firsts. One leading tail visit goes to h.
        D,a = self.D,self.a
        assert not self.delta and self.h>D
        at = {i:min(self.rows[i]) for i in self.high if min(self.rows[i])<=D}
        bounds = {i:(sorted(self.rows[i])[1]-self.ds[i],D) for i in at}
        for i in at:
            _,s,v = sorted(self.rows[i])
            if not D<s<self.h or s>D+a or v<self.h:
                continue
            q = s-D
            new = dict(bounds)
            new[i] = (self.h-self.ds[i],D)
            want = match(new,set(range(1,D+1))-{q,a+q})
            if want is not None:
                self.stats['pivot'] += 1
                self.lift(at,bounds,{q,a+q,s},want,i)
                return True
        return False

    def tail_pivot(self):
        # Complete X first. Prepare a row to release a middle, then augment.
        a,D = self.a,self.D
        assert self.delta and self.h>D
        at,bounds = self.fixed()
        q = max(self.rows[0])-D
        short = {q,a+q,D+q}
        slots = (set(at.values())|self.rows[0])-short
        donors = [self.owner(z) for z in range(1,D+1) if self.fits(z)]
        for i in at:
            f,s,v = sorted(self.rows[i])
            if not f<=D<s<self.h<v:
                continue
            new = dict(bounds)
            new[i] = interval((self.h,v),self.ds[i])
            want = match(new,slots|{s})
            if want is None:
                continue
            for Y in donors:
                if Y==i:
                    continue
                trial = dict(bounds)
                del trial[Y]
                trial[i] = (max(bounds[i][0],new[i][0]),min(bounds[i][1],new[i][1]))
                prep = match(trial,slots)
                if prep is None:
                    continue
                self.stats['tail pivot'] += 1
                self.take(at.pop(Y))
                assert sum(min(self.rows[j])>D for j in self.high)==self.k
                for u in (a+q,q):
                    if u not in self.rows[0]:
                        old = next(t for t in self.rows[0] if (t<=a)==(u<=a) and t<=D)
                        at[self.owner(u)] = old
                        self.exchange(old,u)
                self.rematch(at,prep,trial)
                self.exchange(s,self.h)
                self.augment(at,want)
                return True
        return False

    def basic(self):
        self.reduce()
        if self.x is None:
            return 'early'
        if self.test_chart():
            return 'fixed'
        self.retreat()
        if self.h<=self.D:
            if not self.delta or min(self.rows[0])==self.a+1 or self.fits(self.h):
                self.prefix_finish()
            else:
                self.tail_pair_prefix_hole()
            return 'retreat'
        if self.test_chart():
            return 'retreat'
        if not self.delta and self.pivot():
            return 'pivot'
        if self.delta and self.tail_pivot():
            return 'tail pivot'
        return 'open'

    def solve(self,prepare=True):
        # A trial swap is accepted only if the whole remaining path verifies.
        # If no trial works, preserve a copy of the original reduced state.
        saved = [set(row) for row in self.rows]
        result = self.basic()
        if result!='open' or not prepare:
            return result
        for i,j in combinations(self.high,2):
            for v in sorted(saved[i]):
                for w in sorted(saved[j]):
                    if (v<=self.D)!=(w<=self.D):
                        continue
                    if (need(saved[i]^{v,w})>self.ds[i] or
                        need(saved[j]^{v,w})>self.ds[j]):
                        continue
                    trial = Floor(self.a,saved,self.ds,Counter())
                    trial.exchange(v,w)
                    branch = trial.basic()
                    if branch=='open':
                        continue
                    self.stats.subtract(Counter(t[0] for t in self.trace))
                    self.stats.update(trial.stats)
                    self.stats['prepared '+branch] += 1
                    trial.stats = self.stats
                    self.__dict__.update(trial.__dict__)
                    return 'prepared'
        return 'open'


def check(a,rows,ds,stats):
    c = Floor(a,rows,ds,stats)
    try:
        label = c.solve()
        if label!='open':
            assert c.x is c.h is None
            verify_word(rows,ds,c.trace)
            assert sum(t[0] in ('equal','raise') for t in c.trace)<=1
        else:
            assert c.t0<=c.k and all(t[0]=='hole' for t in c.trace)
    except Exception:
        print('failure',a,rows,ds,c.rows,c.trace,flush=True)
        raise
    stats['result '+label] += 1
    stats['floor '+str(min(1,c.t0-c.k))] += 1
    return c




def build(a,k,rng,mode=None):
    D,n = 2*a,2*a+k-1
    T,b = 3*n,n-1
    x = rng.randint(1,a)
    mode = rng.randrange(5) if mode is None else mode
    if mode==0:
        y = rng.randint(x+1,x+a)
        h = y+a+1
    elif mode==1:
        y = x+a+1
        h = y+rng.randint(1,a+1)
    elif mode==2:
        x,y = a+1,rng.randint(a+2,D+1)
        h = y+rng.randint(1,a+1)
    elif mode==3:
        x,y = a,D+2
        h = y+rng.randint(1,a+1)
    else:
        y = x+a
        h = y+a+1
    pref = sorted(set(range(1,D+1))-{x,y,h})
    post = sorted(set(range(D+1,T+1))-{x,y,h})
    if rng.randrange(6)==0:
        free = pref+post
        rng.shuffle(free)
        longs = [set(free[i::b]) for i in range(b)]
    else:
        F = pref+post[:b-len(pref)]
        S = post[b-len(pref):][:b]
        V = post[-b:]
        for col in [F,S,V]:
            r = rng.choice([0,1,2,4,k,b])
            for _ in range(r):
                i,j = rng.sample(range(b),2)
                col[i],col[j] = col[j],col[i]
        longs = list(map(set,zip(F,S,V)))
    ds = [a]+[max(D,need(L)) for L in longs]
    if min(ds[1:])!=D:
        return
    # Increase some deadlines only as far as needed for density.
    load = sum(Fraction(1,d) for d in ds)
    for _ in range(8*n):
        if load<=1:
            break
        i = rng.randint(1,b)
        d = ds[i]
        if d==D and ds.count(D)==1:
            continue
        ds[i] += rng.choice([1,1,1,k])
        load += Fraction(1,ds[i])-Fraction(1,d)
    if load>1:
        return
    return a,[{x,y}]+longs,ds


def family(a,k):
    D = 2*a
    rows,ds = [{a-1,D-1}],[a]
    override = {a-3:3*a-2,a-2:3*a-1,D-3:D,D-2:D+3}
    for i in range(1,D-1):
        f = i+(i>=a-1) if i<=D-4 else (D if i==D-3 else D-2)
        s,v = D+i+2+(i>=a-2),2*D+i+3
        d = override.get(i,D+2)
        rows.append({f,s,v})
        ds.append(d)
        assert s>d and d<3*a
        assert (s-d<a)==(i<=a-2)
    for j in (1,2):
        rows.append({D+j,2*D+j+1,3*D+j+1})
        ds.append(D+2)
    for j in range(k-2):
        rows.append({3*D+4+3*j,3*D+5+3*j,3*D+6+3*j})
        ds.append((k-2)*(D+2)*(D+3))
    c = Floor(a,rows,ds,Counter())
    assert c.t0==c.k==k and c.h==3*a and min(ds[1:])==D
    assert not c.test_chart()
    c.exchange(3*a-1,3*a)
    c.take(c.h)
    verify_word(rows,ds,c.trace)


def witness(extra=0):
    rows = [{7,15},{1,19,36},{2,20,37},{3,21,38},{4,22,39},
            {5,23,40},{6,25,41},{8,26,42},{14,27,43},{16,28,44},
            {11,29,45},{12,34,46},{13,31,47},{9,32,48},{10,33,49},
            {17,30,50},{18,35,51}]
    ds = [8,18,18,18,18,18,19,18,16,16,18,22,18,23,23,20,18]
    for i in range(extra):
        rows.append({52+3*i,53+3*i,54+3*i})
        ds.append(100*extra)
    return 8,rows,ds


def targeted():
    for a in (8,9,10,14,15,16,24,32,64):
        for k in (2,3,4,7,25):
            family(a,k)
    print('two-parameter family passed')
    for extra in (0,1,5,12,48):
        res = witness(extra)
        c = Floor(*res,Counter())
        assert c.t0==c.k==2+extra
        assert c.basic()=='open' and c.trace==[]
        c.exchange(28,32)
        assert c.pivot()
        verify_word(res[1],res[2],c.trace)
        assert c.x is c.h is None and c.stats['raise']==1
        if extra==0:
            print('escape',c.trace)
    print('padded examples passed')
    for deadline,branch in ((10,'unit helper'),(11,'leading helper')):
        rows = [{5,12},{1,3,14},{2,11,21},{4,15,22},{6,16,23},
                {7,17,24},{8,18,25},{9,19,26},{10,20,27},{28,29,30},{31,32,33}]
        ds = [5,11,deadline,11,11,11,11,11,10,40,40]
        c = check(5,rows,ds,Counter())
        assert c.x is None and c.stats[branch]==1
    rows = [{5,12},{1,2,13},{3,14,22},{4,15,23},{6,16,24},
            {7,18,25},{8,19,26},{9,20,27},{10,21,28},{11,29,30},{31,32,33}]
    ds = [5,11,11,11,10,11,11,11,11,40,40]
    c = check(5,rows,ds,Counter())
    assert c.x is None and c.stats['missing helper']==1
    print('prefix helpers passed')


def crosscheck():
    # Independent of the interval formula, greedy assignment and canonical
    # short triples. Use all legal short triples and a subset search.
    from functools import lru_cache
    rng = Random(907)
    counts = Counter()
    for _ in range(3000):
        res = build(5,2,rng)
        if not res:
            continue
        a,rows,ds = res
        c = Floor(*res,Counter())
        if c.h<=c.D or any(c.counts()[1:]):
            continue
        picks = {i:rng.choice(sorted(rows[i])) for i in c.high if min(rows[i])>c.D}
        at,bounds = c.fixed(picks)
        locks = {i:rows[i]-{at[i]} for i in c.high}
        free = sorted(set(at.values())|rows[0]|{c.h})
        edges = [sum(1<<j for j,t in enumerate(free) if need(locks[i]|{t})<=ds[i])
                 for i in c.high]
        edges.sort(key=int.bit_count)

        @lru_cache(None)
        def cover(mask):
            if not mask:
                return True
            allowed = edges[len(edges)-mask.bit_count()]&mask
            while allowed:
                bit = allowed&-allowed
                if cover(mask^bit):
                    return True
                allowed ^= bit
            return False

        answers = set()
        for ids in combinations(range(len(free)),3):
            short = {free[j] for j in ids}
            if c.delta and max(rows[0]) not in short:
                continue
            if need(short)<=a:
                answers.add(cover((1<<len(free))-1-sum(1<<j for j in ids)))
        feasible = True in answers
        assert c.test_chart(picks)==feasible
        if feasible:
            verify_word(rows,ds,c.trace)
            assert all(locks[i]<=c.rows[i] for i in c.high)
            assert not c.delta or max(rows[0]) in c.rows[0]
        counts[c.delta,feasible] += 1
        if sum(counts.values())==300:
            break
    print('assignment cross-check',counts)


def samples():
    rng = Random(31415)
    stats = Counter()
    for _ in range(45000):
        a = rng.choice([5,6,7,8,14])
        k = rng.choice([2,3,4,rng.randint(5,a+2)])
        res = build(a,k,rng)
        if res:
            c = check(*res,stats)
            if c.x is not None:
                print('open',res,c.h,c.trace)
    print('samples',stats)
    assert stats['result open']==0


if __name__=='__main__':
    targeted()
    crosscheck()
    samples()
