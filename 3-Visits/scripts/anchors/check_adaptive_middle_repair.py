#!/usr/bin/env python3
"""Finite diagnostic for middle-anchor repair; not an unrestricted proof.

Run from the repository root:
    python3 -B 3-Visits/scripts/anchors/check_adaptive_middle_repair.py 8

For each eligible deletion try one deterministic tightened schedule.
The repair exhausts all legal root triples and, if necessary, all single
changes to a middle anchor. All returned calendars are checked independently.
"""
from fractions import Fraction
from functools import lru_cache
from math import lcm
import heapq
import sys


def beta(n):
    return Fraction(4, 3) if n == 2 else 1 + Fraction(2, n*(n*n-1))


def endpoint(n):
    return (n-1,) + (n,)*(n-2) + (n+1,) if n >= 3 else (1, 3)


def boundary(n):
    cap = 3*n-3
    target = beta(n)
    L = lcm(*range(1, cap+1), target.denominator)
    lim = int(target*L)
    w = [0] + [L//d for d in range(1, cap+1)]

    def rec(p, used, low):
        r = n-len(p)
        if r == 1:
            if used+w[cap] > lim:
                return
            d = max(low, (L+lim-used-1)//(lim-used))
            if d > cap:
                return
            ds = p+(d,)
            slack = lim-used-w[d]
            if any(x > 1 and (i == 0 or ds[i-1] < x)
                   and w[x-1]-w[x] <= slack for i,x in enumerate(ds)):
                return
            yield ds
            return
        for d in range(low, (n-1 if not p else cap)+1):
            if used+w[d]+(r-1)*w[cap] <= lim:
                yield from rec(p+(d,), used+w[d], d)

    yield from rec((), 0, 1)


def delete(ds, D):
    v = list(ds)
    v.remove(D)
    return tuple((e, e-min(3, e//D)) for e in v)


def union_bound(ds, D):
    T = 3*(len(ds)-1)
    return sum(min(3-(a-b), T//b)*max(0, a-(a-b)*D)
               for a,b in delete(ds,D) if a-b < 3)


def virtual_word(ds):
    @lru_cache(None)
    def dfs(st):
        if not st:
            return ()
        if st[0][0] <= 0:
            return None
        for t in {s for s,d,k,i in st}:
            if sum(min(k,1+(t-s)//d) for s,d,k,i in st if s<=t)>t:
                return None
        prev = None
        for s,d,k,i in st:
            if (s,d,k) == prev:
                continue
            prev = s,d,k
            v = [(a-1,b,c,j) for a,b,c,j in st if j!=i]
            if k>1:
                v.append((d,d,k-1,i))
            w = dfs(tuple(sorted(v)))
            if w is not None:
                return (i,)+w
        return None
    return dfs(tuple(sorted((d,d,3,i) for i,d in enumerate(ds))))


def positions(w,n):
    ps = [[] for _ in range(n)]
    for t,i in enumerate(w,1):
        ps[i].append(t)
    return ps


def valid(w,ds):
    return len(w)==3*len(ds) and all(
        len(p)==3 and max(p[0],p[1]-p[0],p[2]-p[1])<=d
        for p,d in zip(positions(w,len(ds)),ds))


def match(ds,D,mids,root,free):
    # mids are positions in the virtual calendar. Fix their images;
    # first and third visits may change order, respecting actual deadlines.
    T=3*(len(ds)+1)
    M=[free[m-1] for m in mids]
    busy=set(M)
    slots=[t for t in free if t not in busy]
    jobs=[]
    for i,(d,m) in enumerate(zip(ds,M)):
        a,b=max(1,m-d),min(d,m-1)
        c,e=m+1,min(T,m+d)
        if a>b or c>e:
            return None
        jobs.extend([(a,b,i),(c,e,i)])
    jobs.sort()
    h=[]
    j=0
    w=[len(ds)]*T
    for i,m in enumerate(M):
        w[m-1]=i
    for t in slots:
        while j<len(jobs) and jobs[j][0]<=t:
            a,b,i=jobs[j]
            heapq.heappush(h,(b,i))
            j+=1
        if not h or h[0][0]<t:
            return None
        _,i=heapq.heappop(h)
        w[t-1]=i
    if h or j<len(jobs):
        return None
    assert valid(w,tuple(ds)+(D,))
    return tuple(w)


def triples(n,D):
    T=3*n
    for a in range(1,min(D,T-2)+1):
        for b in range(a+1,min(a+D,T-1)+1):
            for c in range(b+1,min(b+D,T)+1):
                yield a,b,c


def trial(ds,D,w,repair=False,move=False):
    n=len(ds)+1
    ps=positions(w,n-1)
    mids=[p[1] for p in ps]
    used=set(mids)
    for root in triples(n,D):
        free=[t for t in range(1,3*n+1) if t not in root]
        if move:
            for i,m in enumerate(mids):
                for v in range(2,len(free)):
                    if v in used or free[v-1]>2*ds[i]:
                        continue
                    new=mids.copy()
                    new[i]=v
                    u=match(ds,D,new,root,free)
                    if u is not None:
                        return root,u,(i,m,v)
        elif repair:
            u=match(ds,D,mids,root,free)
            if u is not None:
                return root,u
        elif all(max(free[p[0]-1],free[p[1]-1]-free[p[0]-1],
                     free[p[2]-1]-free[p[1]-1])<=d
                 for p,d in zip(ps,ds)):
            u=[n-1]*(3*n)
            for i,t in zip(w,free):
                u[t-1]=i
            assert valid(u,tuple(ds)+(D,))
            return root,tuple(u)
    return None


def run(n):
    # Mutually exclusive stages: sufficient union bound, arbitrary insertion,
    # rematching, one moved anchor, missed by this restricted search.
    counts=[0]*5
    missed=[]
    for ds in boundary(n):
        if ds==endpoint(n):
            continue
        choices=[]
        for D in sorted(set(ds),reverse=True):
            if D<2:
                continue
            vv=delete(ds,D)
            if all(b>=1 for a,b in vv) and sum(
                    Fraction(1,b) for a,b in vv)<beta(n-1):
                choices.append((D,vv))
        if any(union_bound(ds,D)<D-1 for D,vv in choices):
            counts[0]+=1
            continue
        work=[]
        for D,vv in choices:
            d=tuple(a for a,b in vv)
            v=tuple(b for a,b in vv)
            w=virtual_word(v)
            if w is not None:
                assert valid(w,v)
                work.append((d,D,w))
        if any(trial(d,D,w) for d,D,w in work):
            counts[1]+=1
        elif any(trial(d,D,w,repair=True) for d,D,w in work):
            counts[2]+=1
        elif any(trial(d,D,w,move=True) for d,D,w in work):
            counts[3]+=1
        else:
            counts[4]+=1
            missed.append(ds)
    print(n, 'total',sum(counts),'stages',counts,'missed',missed,flush=True)
    return counts,missed


if __name__=='__main__':
    expected={
        4:[2,3,0,1,0],
        5:[19,22,1,1,0],
        6:[79,127,2,3,1],
        7:[415,798,3,7,2],
        8:[2442,5273,7,16,6],
    }
    for n in range(4,int(sys.argv[1])+1):
        counts,missed=run(n)
        if n in expected:
            assert counts==expected[n],(n,counts)
            for ds in missed:
                assert (min(ds)>=n-1 or max(ds)<=n+1 or
                        len(set(ds))<=2 and sum(Fraction(1,d) for d in ds)<=1),ds
