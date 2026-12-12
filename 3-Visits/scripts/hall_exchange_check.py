#!/usr/bin/env python3
"""Exhaustive middle-anchor exchange diagnostics for finite three-visit schedules.

Usage: python3 hall_exchange_check.py [max_n] (default 4).
Deadlines >=3*n-2 induce identical windows. Enumerate all effective profiles
having some realization with reciprocal density <=1, not merely a deadline box.
Equal-deadline labels are quotiented by symmetry.
"""
from collections import deque
from fractions import Fraction
from itertools import combinations_with_replacement
from heapq import heappush, heappop
import argparse


def admissible_profiles(n):
    cap = 3*n-2
    for ds in combinations_with_replacement(range(1, cap+1), n):
        if cap in ds:
            # The cap denotes any actual deadline >=cap, independently.
            ok = sum(Fraction(1,d) for d in ds if d < cap) < 1
        else:
            ok = sum(Fraction(1,d) for d in ds) <= 1
        if ok:
            yield ds


def windows(ds, ms):
    T = 3*len(ds)
    return tuple(w for d,m in zip(ds,ms) for w in (
        (max(1,m-d),min(d,m-1)), (m,m), (m+1,min(T,m+d))))


def deficiency(ds, ms):
    """Maximum number of unmatched jobs; includes singleton anchors as jobs."""
    ws = sorted(windows(ds,ms)); T = 3*len(ds)
    q = []; j = matched = 0
    for t in range(1,T+1):
        while j < T and ws[j][0] <= t:
            heappush(q,ws[j][1]); j += 1
        while q and q[0] < t:
            heappop(q)
        if q:
            heappop(q); matched += 1
    return T-matched


def hall_intervals(ds, ms):
    """Positive interval overloads, for independent Hall-DP checks."""
    ws = windows(ds,ms); T = 3*len(ds)
    return {(a,b):h for a in range(1,T+1) for b in range(a,T+1)
            if (h:=sum(a<=l and r<=b for l,r in ws)-(b-a+1)) > 0}


def hall_deficiency(ds,ms):
    hs = hall_intervals(ds,ms); T=3*len(ds); f=[0]*(T+1)
    for b in range(1,T+1):
        f[b]=max([f[b-1]]+[f[a-1]+hs.get((a,b),0) for a in range(1,b+1)])
    return f[T]


def anchor_states(ds):
    T=3*len(ds)
    def rec(ms):
        i=len(ms)
        if i==len(ds):
            yield ms; return
        lo=ms[-1]+1 if i and ds[i]==ds[i-1] else 2
        for t in range(lo,min(2*ds[i],T-1)+1):
            if t not in ms:
                yield from rec(ms+(t,))
    yield from rec(())


def canonical(ds, ms):
    a=list(ms); i=0
    while i<len(ds):
        j=i+1
        while j<len(ds) and ds[j]==ds[i]: j+=1
        if j-i>1: a[i:j]=sorted(a[i:j])
        i=j
    return tuple(a)


def neighbors(ds,ms,swaps=True):
    T=3*len(ds); taken=set(ms)
    for i,(d,m) in enumerate(zip(ds,ms)):
        for t in range(2,min(2*d,T-1)+1):
            if t not in taken:
                yield canonical(ds,ms[:i]+(t,)+ms[i+1:])
        if swaps:
            for j in range(i+1,len(ms)):
                t=ms[j]
                if ds[j]!=d and t<=2*d and m<=2*ds[j]:
                    yield canonical(ds,ms[:i]+(t,)+ms[i+1:j]+(m,)+ms[j+1:])


def escape_distances(ds, vals, swaps=True):
    """Shortest chain of constant D followed by a strict decrease in D.
    Reverse BFS starts at every positive state with a strictly better neighbor.
    The graph is undirected; absent positive states have no nonincreasing escape.
    """
    dist={}; q=deque()
    for m,v in vals.items():
        if v and any(vals[k]<v for k in neighbors(ds,m,swaps)):
            dist[m]=1; q.append(m)
    while q:
        m=q.popleft(); v=vals[m]
        for k in neighbors(ds,m,swaps):
            if k not in dist and vals[k]==v:
                dist[k]=dist[m]+1; q.append(k)
    return dist


def check_example(ds,ms,expected_d,expected_escape):
    vals={m:deficiency(ds,m) for m in anchor_states(ds)}
    assert vals[ms]==expected_d==hall_deficiency(ds,ms)
    assert escape_distances(ds,vals)[ms]==expected_escape
    return vals


def regressions():
    ds=(2,3,6); m=(2,4,6)
    v=check_example(ds,m,1,2)
    assert min(v[k] for k in neighbors(ds,m))==1
    assert [v[k] for k in (m,(2,4,7),(2,5,7))]==[1,1,0]
    word='AABABCCBC'
    for i,d in enumerate(ds):
        times=[j for j,c in enumerate(word,1) if c==chr(65+i)]
        assert len(times)==3 and times[1]==(2,5,7)[i]
        assert max(times[0],times[1]-times[0],times[2]-times[1])<=d
    ds=(3,4,4,6)
    v=check_example(ds,(4,5,6,8),1,4)
    m=(4,6,8,9); area=lambda x:sum(hall_intervals(ds,x).values())
    assert v[m]==1 and area(m)==1
    assert all(v[k]>1 or (v[k]==1 and area(k)>1) for k in neighbors(ds,m))
    assert [v[k] for k in (m,(2,6,8,9),(2,7,8,9))]==[1,1,0]
    assert [area(k) for k in (m,(2,6,8,9),(2,7,8,9))]==[1,2,0]


def run(n):
    profiles=states=feasible=plateaus=barriers=longest=0
    move_barriers=move_longest=0; witness=None
    for ds in admissible_profiles(n):
        profiles+=1
        vals={m:deficiency(ds,m) for m in anchor_states(ds)}
        states+=len(vals); feasible+=sum(v==0 for v in vals.values())
        # Hall interval DP is a separate check for n<=3.
        if n<=3:
            assert all(v==hall_deficiency(ds,m) for m,v in vals.items())
        for swaps in (True,False):
            dist=escape_distances(ds,vals,swaps)
            missing=sum(v>0 and m not in dist for m,v in vals.items())
            mx=max(dist.values(),default=0)
            if swaps:
                barriers+=missing
                plateaus+=sum(d>1 for d in dist.values())+missing
                if mx>longest:
                    longest=mx; witness=(ds,next(m for m,d in dist.items() if d==mx))
            else:
                move_barriers+=missing; move_longest=max(move_longest,mx)
    print(dict(n=n,profiles=profiles,states=states,feasible=feasible,
          positive=states-feasible,plateaus=plateaus,barriers=barriers,
          max_escape=longest,witness=witness,move_only_barriers=move_barriers,
          move_only_max_escape=move_longest),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('max_n',type=int,nargs='?',default=4)
    args=p.parse_args();regressions()
    for n in range(2,args.max_n+1):run(n)
