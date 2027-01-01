#!/usr/bin/env python3
"""Repair at D=2a-1, delta=m. Column C starts at index zero."""
from collections import Counter
from itertools import combinations
from random import Random

from check_hall_equal_donors import Calendar, need
from check_hall_penultimate import verify_word
from check_hall_prefix_slack import Slack


class Odd(Slack):
    def __init__(self,a,rows,ds,stats):
        m = ds.count(a)
        Calendar.__init__(self,a,m,rows,stats,ds)
        self.r = a-m
        self.D,self.Z,self.T = 2*a-1,2*a,3*len(rows)
        assert self.b==2*self.r-1 and m>=1 and self.r>=2
        assert ds[:m]==[a]*m and min(ds[m:])>=self.D
        assert self.x==0
        x,y = sorted(rows[0])
        assert ((x<=a and y-x<=a+1) or (x==a+1 and y<=2*a+1)
                or (1<=x<=2*a<y<=3*a and y-2*a<=(x-1)%a+1))
        self.rigid = (y-x)%a==0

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
                    if i in self.low and i != self.x and u==max(self.rows[i]):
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

    def bridge(self):
        return next((i for i in self.regular_shorts() if self.Z in self.rows[i]
                     and max(self.rows[i])>self.Z),None)

    def middle(self,i):
        return sorted(self.rows[i])[1]-self.a

    def ordinary(self):
        return sorted(self.regular_shorts(),key=self.middle)

    def until_prefix(self):
        # No change to X. The duplicate pull also works with a bridge.
        if self.h<=self.D:
            return
        if self.duplicates():
            self.pull()
            return
        self.rounds(self.missing())
        self.cover()
        self.delay()
        Qs = self.prefix_shorts()
        E = {self.middle(i) for i in self.ordinary()}-{0,self.a}
        extra = int(self.zero is not None)
        free = sorted(set(range(1,self.a+1))-E)
        self.compact(Qs)
        q = min(self.selected())-self.Z
        W = E|set(free[:len(Qs)+1+extra])
        if self.bridge() is not None:
            W.add(self.a)
        assert len(W)>=self.m and all(self.owner(v) in self.low for v in W)
        j = next(i for i in free if q<=i<self.a and self.a+i not in self.rows[self.x])
        release,direct = self.release(Qs,j,free,W)
        assert release is not None and all(self.owner(v) in self.low for v in W)
        self.shift(q)
        self.exchange(release,self.h)
        if direct:
            self.take(self.h)
        else:
            self.stats['release'] += 1

    def cover(self):
        # Keep positive B indices covered. Index 0 has a movable first.
        self.zero = None
        for i in self.ordinary():
            j = self.middle(i)
            if j==0:
                self.zero = i
            elif j<self.a:
                t = self.owner(j)
                if t not in self.regular_shorts()+[self.x] or t==self.zero:
                    self.exchange(min(self.rows[i]),j)

    def delay(self):
        group = self.ordinary()
        self.sort_column(group,2)
        fixed = self.frozen | self.rows[self.x]
        top = 3*self.a+1
        for i in reversed(group):
            t = max(self.rows[i])
            target = min(top-1,self.Z+self.middle(i))
            if self.middle(i)==self.a:
                fixed = fixed | {self.Z}
            while target in fixed:
                target -= 1
            assert target>=t
            while t<target:
                v = t+1
                while v in fixed:
                    v += 1
                self.exchange(t,v)
                t = v
            top = t

    def compact(self,Qs):
        # Also make the zero-index first as early as possible.
        if self.zero is not None:
            self.stats['zero middle'] += 1
            u = min(v for v in range(1,self.a) if self.owner(v) in
                    self.order+Qs+[self.zero,None])
            self.exchange(min(self.rows[self.zero]),u)
        while Qs:
            v = max(max(self.rows[i]) for i in Qs)
            u = min([min(self.rows[i]) for i in self.order]+[self.h])
            if v<=u:
                break
            self.exchange(v,u)

    def shift(self,q):
        if self.h==self.Z+q:
            return
        self.rematch()
        for v in reversed(self.selected()):
            self.exchange(v,self.h)
            if v==self.Z+q:
                break
        assert self.h==self.Z+q

    def normalize(self):
        while self.missing() or self.bridge() is not None:
            self.until_prefix()
            if self.x is None:
                return
            if self.missing():
                self.exchange(max(self.rows[self.missing()[0]]),self.h)
                self.stats['missing'] += 1
            elif self.bridge() is not None:
                self.exchange(max(self.rows[self.bridge()]),self.h)
                self.stats['bridge'] += 1
        if self.m==1:
            self.single()
            return
        if min(self.rows[self.x])==self.Z:
            self.until_prefix()
            if self.duplicates():
                self.exchange(min(self.rows[self.duplicates()[0]]),
                              max(self.rows[self.regular_shorts()[0]]))
            self.stats['two tail'] += 1
            self.terminal_rounds()
            self.frozen = set()
            self.cover()
            self.delay()
            self.compact(self.prefix_shorts())
            self.expose(self.a)
            self.take(self.h)
            return
        if self.h<=self.D:
            self.exchange(max(self.rows[self.regular_shorts()[0]]),self.h)
        if self.duplicates():
            self.exchange(min(self.rows[self.duplicates()[0]]),
                          max(self.rows[self.regular_shorts()[0]]))
        assert not self.duplicates()
        self.rounds([])

    def direct(self):
        a = self.a
        k,y = sorted(self.rows[self.x])
        assert 1<=k<a and y==a+k
        self.cover()
        self.delay()
        self.compact([])
        self.shift(k)
        self.take(self.h)

    def donate(self):
        # Give X a prefix date. Keep a matched second and last on the donor.
        self.delay()
        group = self.ordinary()
        for i in group:
            if self.fits(min(self.rows[i])):
                self.take(min(self.rows[i]))
                return
        self.stats['gap from B'] += 1
        for i in sorted(group,key=lambda i:min(self.rows[i]),reverse=True):
            f,v,_ = sorted(self.rows[i])
            if self.a+f!=v:
                self.swap_first(v,self.a+f)
        self.delay()
        self.take(sorted(self.rows[group[0]])[1])

    def change_b(self,i,j):
        v = sorted(self.rows[i])[1]
        w = self.a+j
        if self.owner(w) in self.order:
            self.swap_first(v,w)
        else:
            assert self.owner(w) in self.prefix_shorts()
            self.exchange(v,w)

    def clear_b(self,k,l):
        # Give the pair A_k,C_l an available B_j with l<=j<=k.
        a = self.a
        rows = {self.middle(i):i for i in self.ordinary()}
        if k<a:
            p = k
            while p in rows:
                p += 1
            if p<a:
                if p>k:
                    self.stats['up chain'] += 1
                    self.sort_column(self.ordinary(),0)
                    for h in range(p-1,k-1,-1):
                        self.change_b(rows[h],h+1)
                return k
        p = max(i for i in range(1,a) if i not in rows)
        if p>=l:
            return p
        self.stats['down chain'] += 1
        self.sort_column(self.ordinary(),2)
        j = l
        for h in range(p+1,j+1):
            self.change_b(rows[h],h-1)
        return j

    def tail(self):
        a = self.a
        x,y = sorted(self.rows[self.x])
        l = y-self.Z
        Q, = self.prefix_shorts()
        if x==a and l in (0,a):
            self.stats['corner'] += 1
            self.cover()
            self.delay()
            self.compact([Q])
            self.shift(a-l)
            self.take(self.h)
            return
        if x<=a:
            k = x
            self.zero = None
            self.compact([Q])
            j = self.clear_b(k,l)
            z = a+j
        else:
            k = j = x-a
            z = k
        self.cover()
        self.delay()
        self.compact([Q])
        if self.zero is not None and z in self.rows[self.zero]:
            self.exchange(z,min(self.rows[Q]))
        q = min(v for v in self.rows[Q] if v<=a and v!=z and v!=j)
        assert q<a and q!=k
        if z<=a:
            if z not in self.rows[Q]:
                self.swap_first(max(self.rows[Q]-{q}),z)
            w, = self.rows[Q]-{q,z}
            self.swap_first(w,a+q)
        else:
            v,w = sorted(self.rows[Q]-{q})
            if w!=a+q:
                self.swap_first(w,a+q)
            self.swap_first(v,z)
        assert self.rows[Q]=={q,a+q,z}
        if k==l:
            self.shift(q)
            self.exchange(z,self.h)
            self.take(self.h)
        else:
            self.take(z)
            self.direct()

    def assign(self,positions,want):
        # Each position has a current prefix date and a lower bound.
        at = [v for v,b in positions]
        assert set(at)==set(want)
        for i in sorted(range(len(at)),key=lambda j:positions[j][1],reverse=True):
            assert want[i]>=positions[i][1]
            j = at.index(want[i])
            if self.owner(at[i])!=self.owner(at[j]):
                self.exchange(at[i],at[j])
            at[i],at[j] = at[j],at[i]

    def plan_one(self,want,h=None):
        pos = [(min(self.rows[i]),sorted(self.rows[i])[1]-self.ds[i]) for i in self.order]
        if h is not None:
            pos.append((self.h,-1))
            want = want+[h]
        self.assign(pos,want)

    def single(self):
        a,D,Z = self.a,self.D,self.Z
        x,y = sorted(self.rows[0])
        all_days = set(range(1,D+1))
        if y<=D:
            self.rounds([])
            if y==a+x:
                self.direct()
                return
            if x>a or (y>a and y<a+x):
                j = 1 if x>a else y-a
                v = y if x>a else x
                self.stats['single late'] += 1
                self.rematch()
                for u in range(self.T-1,D+self.b,-1):
                    self.exchange(u,self.h)
                self.take(j)
                self.exchange(v,j+1)
                self.order = self.order[j:]
                self.rematch()
                for u in range(D+self.b,D+j,-1):
                    self.exchange(u,self.h)
                self.exchange(j+1,self.h)
                self.take(j+1)
                return
            t = a+x
            self.shift(x)
            self.rematch(t,y)
            self.take(t)
            self.exchange(y,self.h)
            self.take(self.h)
            return
        self.until_prefix()
        self.terminal_rounds()
        l = y-Z
        if x==Z:
            if l>=a-1:
                self.expose(a)
                self.take(self.h)
                return
            M, = self.duplicates()
            leaders = sorted((min(v for v in self.rows[i] if v>D),i) for i in self.high)
            pos = [(self.h,-2),(min(self.rows[M]),-1)]
            pos += [(max(v for v in self.rows[i] if v<=D),w-self.ds[i]) for w,i in leaders]
            self.assign(pos,list(range(1,D+1)))
            donor = self.owner(a)
            assert a>=3 and leaders[a-3] == (D+a,donor)
            self.take(a)
            self.exchange(y,self.h)
            for i in range(l-1,0,-1):
                self.exchange(Z+i,self.h)
            if donor==M:
                self.stats['single double'] += 1
                self.take(self.h)
            else:
                self.stats['single reorder'] += 1
                self.exchange(2,self.h)
                self.pairs([i for i in self.high if i!=donor])
                self.plan_one(sorted(all_days-{1,a,D}),D)
                self.take(self.h)
            return
        if x==a and l==0:
            self.plan_one(sorted(all_days-{a,1}),1)
            self.exchange(self.T,self.h)
            for v in range(self.T-1,Z+a-1,-1):
                self.exchange(v,self.h)
            self.take(self.h)
            return
        if l==a:
            self.expose(D)
            self.exchange(Z,self.h)
            self.take(self.h)
            return
        p = max(1,l)
        if x in (p,a+p):
            self.expose(a+p if x==p else p)
            self.take(self.h)
        elif x<=a:
            want = sorted(all_days-{p,a+p})
            self.plan_one([a+p if v==x else v for v in want],p)
            self.take(a+p)
            self.exchange(x,self.h)
            self.take(self.h)
        else:
            self.expose(p)
            self.take(x-a)
            self.exchange(x,a+p)
            self.exchange(x-a,self.h)
            self.take(self.h)

    def run(self):
        self.normalize()
        if self.x is None:
            return
        x,y = sorted(self.rows[self.x])
        if y<=self.D:
            if y==x+self.a:
                self.direct()
                return
            self.donate()
        self.tail()


def check(a,rows,ds,stats):
    c = Odd(a,rows,ds,stats)
    try:
        c.run()
        assert c.h is c.x is None
        verify_word(rows,ds,c.trace)
        kinds = [s[0] for s in c.trace if s[0] in ('equal','raise')]
        assert len(kinds)<=1
        if c.m>1:
            assert 'raise' not in kinds
        assert not kinds or (max(rows[0])-min(rows[0]))%a!=0
    except Exception:
        print('FAIL',a,c.m,rows,ds,c.trace[-12:],c.rows,c.h,c.x,flush=True)
        raise
    stats['zero' if not kinds else 'one'] += 1
    stats['cases'] += 1


def kernel_starts(a):
    """All reduced n=a patterns after aligning firsts and lasts."""
    days = set(range(1,3*a+1))
    prefix = set(range(1,2*a+1))

    def add_prefix(free,shorts,q,prev=()):
        if q:
            for row in combinations(sorted(free & prefix),3):
                if row>prev and need(row)<=a:
                    yield from add_prefix(free-set(row),shorts+[row],q-1,row)
        else:
            for h in sorted(free):
                row = tuple(sorted(free-{h}))
                if need(row)<=2*a-1:
                    yield tuple(sorted(shorts))+(row,(h,))

    for x,y in combinations(range(1,3*a+1),2):
        if y<=2*a:
            if not ((x<=a and y-x<=a+1) or x==a+1):
                continue
        elif x>2*a or (x-1)%a+1 < y-2*a:
            continue
        X = {x,y}
        blocked = sorted({i for i in range(1,a+1) if {i,2*a+i}&X})
        free = days-X
        # Never delete the last column. Its periodic row can survive.
        if a not in blocked:
            blocked.append(a)
        for q in range(min(a-2,1+int(y>2*a))+1):
            for js in combinations(blocked,a-2-q):
                def arrange(rest,shorts):
                    if len(shorts)==len(js):
                        yield from add_prefix(rest,shorts,q)
                        return
                    j = js[len(shorts)]
                    if a+j not in rest:
                        return
                    for f in range(j,(a if j in X else j)+1):
                        for l in range(1 if 2*a+j in X else j,j+1):
                            row = (f,a+j,2*a+l)
                            if set(row)<=rest:
                                yield from arrange(rest-set(row),shorts+[row])
                for state in arrange(free,[]):
                    yield (x,y),state


def kernel_distance(a,X,start):
    # A search modulo permutations of the full short labels.
    # Every edge is a single exchange, including those with the hole.
    limits = [a]*(a-2)+[2*a-1,3*a]
    queue = [(start,0)]
    seen = {start}
    for rows,depth in queue:
        if need(X+rows[-1])<=a:
            return depth
        for j in reversed(range(1,a)):
            for i in range(j):
                for u in rows[i]:
                    for v in rows[j]:
                        ri = tuple(sorted((set(rows[i])-{u})|{v}))
                        if need(ri)>limits[i]:
                            continue
                        rj = tuple(sorted((set(rows[j])-{v})|{u}))
                        if j<a-1 and need(rj)>limits[j]:
                            continue
                        new = list(rows)
                        new[i],new[j] = ri,rj
                        new = tuple(sorted(new[:-2])+new[-2:])
                        if new not in seen:
                            if need(X+new[-1])<=a:
                                return depth+1
                            queue.append((new,depth+1))
                            seen.add(new)
    raise AssertionError((a,X,start))


def kernels():
    totals = (39,444,2420,5009,4024,966)
    for a in range(2,8):
        count = Counter(kernel_distance(a,X,s) for X,s in kernel_starts(a))
        assert sum(count.values())==totals[a-2] and max(count)<=5
        print('kernel',a,sum(count.values()),dict(count),flush=True)


def exhaustive(m,r):
    a,b = m+r,2*r-1
    D,T = 2*a-1,3*(m+b)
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
        if y<=D+1:
            if not ((x<=a and y-x<=a+1) or x==a+1):
                continue
        elif x>D+1 or (x-1)%a+1 < y-D-1:
            continue
        extend([{x,y}],days-{x,y})
    print('exhaustive',m,r,dict(stats),flush=True)


def build(m,r,rng,tight):
    a,b = m+r,2*r-1
    D,T = 2*a-1,3*(m+b)
    i = rng.randint(1,a)
    pair = [(i,i+rng.randint(1,a)),(i,a+i),
            (min(i,a-1),min(i,a-1)+a+1),(a+1,rng.randint(a+2,D+2))]
    if tight:
        x,y = rng.choice(pair)
        h = y+(a+1 if x<=a and y-x<=a else rng.randint(1,a+1))
        if h>T:
            return
        assert need({x,y,h}) == a+1
    else:
        x,y = rng.choice(pair+[(i,D+1+rng.randint(1,i)),(a+i,D+1+rng.randint(1,i))])
        h = rng.choice([T,rng.randint(1,D),rng.randint(D+1,3*a)])
        if h in (x,y):
            return
    free = set(range(1,T+1))-{x,y,h}
    possible = [j for j in range(1,a+1) if {j,a+j,D+1+j}<=free]
    if len(possible)<m-1:
        return
    rows = [{x,y}]
    for j in rng.sample(possible,m-1):
        row = {j,a+j,D+1+j}
        rows.append(row)
        free -= row
    # Turn some ordinary rows into prefix triples. Try several missing counts.
    t = rng.choice([0,1,rng.randint(0,b)])
    surplus = t+int(y>D)+int(x>D)-int(h<=D)+int(any(a in row and D+1 in row for row in rows[1:]))
    if surplus<0: return
    Q = min(surplus,m-1)
    if rng.randrange(3)==0:
        Q = rng.randint(0,Q)
    for row in rows[1:Q+1]:
        if not any(u<=D for u in free):return
        v = rng.choice(sorted(u for u in free if u<=D))
        w = max(row)
        row ^= {v,w}
        free ^= {v,w}
    prefix = sorted(u for u in free if u<=D)
    tail = sorted(free-set(prefix))
    count = max(b-t,(len(prefix)+2)//3)
    if count>b or count>len(prefix):return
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
        m = rng.choice([1,1,2,3,rng.randint(4,14),rng.randint(4,14)])
        r = rng.randint(2,10)
        out = build(m,r,rng,tight)
        if out:
            try:
                check(*out,stats)
            except Exception:
                print('failure',m,r,out,flush=True)
                raise
    print('tightenings' if tight else 'partial',dict(stats),flush=True)


def all_two(a):
    # Exhaust short layouts and holes, with a fixed long completion.
    b = 2*a-5
    T = 3*(b+2)
    stats = Counter()
    for x,y in combinations(range(1,3*a+1),2):
        if y<=2*a:
            if not ((x<=a and y-x<=a+1) or x==a+1):
                continue
        elif x>2*a or (x-1)%a+1 < y-2*a:
            continue
        for tr in combinations(sorted(set(range(1,3*a+1))-{x,y}),3):
            if need(tr)>a:
                continue
            days = set(range(1,T+1))-{x,y}-set(tr)
            for h in sorted(days):
                rest = sorted(days-{h})
                longs = [set(rest[i::b]) for i in range(b)]
                check(a,[{x,y},set(tr)]+longs,[a,a]+[max(2*a-1,need(row)) for row in longs],stats)
    print("two",a,dict(stats),flush=True)


def targeted():
    stats = Counter()
    for a,shorts,h in [
        (6,[{5,16},{4,10,15},{6,11,17},{1,2,3}],21),
        (5,[{3,9},{1,6,11}],13),
        (3,[{1,2}],6),
    ]:
        D = 2*a-1
        b = D-2*len(shorts)
        rest = sorted(set(range(1,3*(b+len(shorts))+1))-{h}-set.union(*shorts))
        longs = [set(rest[i::b]) for i in range(b)]
        check(a,shorts+longs,[a]*len(shorts)+[max(D,need(row)) for row in longs],stats)
    assert stats['down chain'] and stats['equal'] and stats['raise']
    print('targeted',dict(stats),flush=True)


if __name__ == '__main__':
    kernels()
    targeted()
    exhaustive(1,2)
    all_two(4)
    all_two(5)
    samples(2500,False)
    samples(2500,True)
