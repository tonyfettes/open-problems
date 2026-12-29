#!/usr/bin/env python3
"""Exact mixed Hall certificates for supported-anchor exchange edges."""
from collections import Counter
from itertools import combinations_with_replacement
import json
from heapq import heappush, heappop
from pathlib import Path
from random import Random

from hall_exchange_check import canonical, deficiency, windows
import check_hall_stratified_initialization as strata
import check_hall_supported_exchange as supported


def table(ws, T):
    h = [[0]*(T+2) for _ in range(T+2)]
    for l, r in ws:
        assert 1 <= l <= r <= T
        h[l][r] += 1
    for a in range(T, 0, -1):
        for b in range(1, T+1):
            h[a][b] += h[a+1][b] + h[a][b-1] - h[a+1][b-1]
    for a in range(1, T+1):
        for b in range(a, T+1):
            h[a][b] -= b-a+1
    return h


def dp(h, T, k=None):
    f = [0]*(T+1)
    for b in range(1, T+1):
        f[b] = max(f[b-1], max(f[a-1] + (h[a][b] if k is None else
                    max(h[a][b], k[a][b])) for a in range(1, b+1)))
    return f[T], tuple(b for b in range(1, T+1) for _ in range(f[b]-f[b-1]))


def certificates(h, T, D):
    pos = [(a,b,h[a][b]) for a in range(1,T+1) for b in range(a,T+1) if h[a][b]>0]
    return [p for p in combinations_with_replacement(range(1,T+1),D)
            if all(sum(a<=t<=b for t in p)>=z for a,b,z in pos)]


def check_edge(ds, x, y, D, h, stats):
    T = 3*len(ds); E = deficiency(ds,y); k = table(windows(ds,y),T)
    assert E == D and dp(k,T)[0] == E
    M, p = dp(h,T,k)
    assert all(sum(a<=t<=b for t in p)>=max(h[a][b],k[a][b])
               for a in range(1,T+1) for b in range(a,T+1))
    rem = set(zip(ds,x))-set(zip(ds,y)); add = set(zip(ds,y))-set(zip(ds,x))
    B = [w for i,pair in enumerate(zip(ds,x)) if pair not in rem
         for w in windows(ds,x)[3*i:3*i+3]]
    delta = dp(table(B,T),T)[0]
    assert D<=M<=2*D-delta and D-delta<=3*len(rem)
    if delta == D:
        assert M==D and supported.core(ds,x)==supported.core(ds,y)
    if len(rem)==1:
        d,a = next(iter(rem)); e,b = next(iter(add)); assert d==e
        assert abs(a-b)<=d and M-D<=2
        if abs(a-b)==1 or min(a,b)>=d:
            assert M-D<=1
    stats[len(rem),D,delta,M-D] += 1


def regression():
    ds=(4,6,6,6,7); x=(8,9,10,11,12); y=(7,9,10,11,12); T=15
    assert supported.valid(ds,x) and supported.valid(ds,y)
    assert deficiency(ds,x)==deficiency(ds,y)==2
    h,k=table(windows(ds,x),T),table(windows(ds,y),T)
    assert k[3][7]==1 and h[8][15]==2
    assert dp(h,T,k)==(3,(7,12,15))
    cx,cy=certificates(h,T,2),certificates(k,T,2)
    overlap=max(sum((Counter(p)&Counter(q)).values()) for p in cx for q in cy)
    assert overlap==1 and (9,10) in cx and (7,10) in cy
    assert (12,15) in cx and all(p[0]<=7 for p in cy)
    print('unit relocation: no common minimum certificate; turnover = 1',flush=True)


def merge(h,k):
    return [list(map(max,a,b)) for a,b in zip(h,k)]


def fixed_chains(data):
    for key in ('original','reduced'):
        for c in data[key]:
            ds,x=tuple(c['ds']),tuple(c['ms']); T=3*len(ds); D=deficiency(ds,x)
            allh=table(windows(ds,x),T); old=D; moves=c['moves']
            if key=='reduced' and (c['n'],c['index'])==(40,73):
                moves=[[[[17,27],[21,21]],[[17,21],[21,27]]], [[[17,21]],[[17,25]]]]
            for move in moves:
                y=supported.apply_move(ds,x,move); E=deficiency(ds,y)
                assert E<=old
                allh=merge(allh,table(windows(ds,y),T)); x,old=y,E
            assert old<D
            M,p=dp(allh,T); assert M==D
            if key=='original':assert old<=1
            print('fixed chain',key,c['n'],c['index'],p,flush=True)


def feasible(ds,ms,piv):
    # EDF on duplicate-date capacities; no date shift or deadline rounding.
    ws=sorted(windows(ds,ms)); q=[]; j=matched=0; T=len(ws)
    for t in range(1,T+1):
        while j<T and ws[j][0]<=t:heappush(q,ws[j][1]);j+=1
        if q and q[0]<t:return False
        for _ in range(1+piv.count(t)):
            if q:heappop(q);matched+=1
    return matched==T


def fixed_barrier(data):
    c=data['barrier']; ds,x=tuple(c['ds']),tuple(c['ms']); T=3*len(ds)
    piv=(58,58); rng=Random(874331); D=deficiency(ds,x); dom=supported.domains(ds)
    assert D==2 and feasible(ds,x,piv)
    accepted=0; allh=table(windows(ds,x),T)
    for attempts in range(1,418):
        i=rng.randrange(len(ds)); a,b=dom[i]; t=rng.randint(a,b); m=x[i]
        if t==m:continue
        y=list(x)
        if t in x:
            j=x.index(t); a,b=dom[j]
            if not a<=m<=b:continue
            y[j]=m
        y[i]=t; y=canonical(ds,tuple(y))
        if y==x or not feasible(ds,y,piv):continue
        assert supported.valid(ds,y) and deficiency(ds,y)<=D
        allh=merge(allh,table(windows(ds,y),T)); accepted+=1; x=y
        if deficiency(ds,x)<D:break
    assert attempts==417 and deficiency(ds,x)==1 and dp(allh,T)[0]==2
    assert all(sum(a<=t<=b for t in piv)>=allh[a][b]
               for a in range(1,T+1) for b in range(a,T+1))
    print('fixed barrier',piv,'attempts',attempts,'accepted moves',accepted,flush=True)


def main():
    regression(); stats=Counter(); rng=Random(54993)
    data=json.loads((Path(__file__).resolve().parents[2]/'data'/'hall_exchange'/'hall_supported_exchange_cases.json').read_text())
    fixed_chains(data); fixed_barrier(data)
    starts=[(tuple(c['ds']),tuple(c['ms'])) for c in data['reduced']]
    starts += [(tuple(c['ds']),tuple(c['ms'])) for c in data['potentials'].values()]
    def scan(ds,x):
        D=deficiency(ds,x); T=3*len(ds); h=table(windows(ds,x),T)
        assert dp(h,T)[0]==D
        for y in sorted(set(supported.neighbors(ds,x))):
            if deficiency(ds,y)==D:
                check_edge(ds,x,y,D,h,stats)
    for ds,x in sorted(starts,key=lambda p:len(p[0])):
        scan(ds,x)
    print('fixture edges',sum(stats.values()),flush=True)
    for _ in range(2500):
        n=rng.randrange(4,10); ds=strata.sample(n,rng); x=[]
        for a,b in supported.domains(ds):
            free=[t for t in range(a,b+1) if t not in x]
            if not free:break
            x.append(rng.choice(free))
        if len(x)!=n:continue
        x=canonical(ds,tuple(x)); D=deficiency(ds,x)
        if 2<=D<=3:scan(ds,x)
    print('edges',sum(stats.values()), 'turnover histogram',
          sorted(Counter({r:sum(v for key,v in stats.items() if key[-1]==r)
                          for r in {key[-1] for key in stats}}).items()),flush=True)
    print('noncore edges',sum(v for (_,D,delta,r),v in stats.items() if D==delta),flush=True)
    print('relocations',sum(v for (k,*_),v in stats.items() if k==1),flush=True)
    print('swaps',sum(v for (k,*_),v in stats.items() if k==2),flush=True)


if __name__=='__main__':
    main()
