#!/usr/bin/env python3
"""Construct supported anchors by phase-stratum matching (exact rational endpoints)."""
from collections import Counter
from fractions import Fraction as Q
from heapq import heappush, heappop
from math import floor, ceil, lcm
from itertools import combinations_with_replacement
from random import Random
import argparse
from hall_exchange_check import deficiency


def match_intervals(jobs, T):
    """jobs=(lo,hi,key); return a maximum matching key->date."""
    jobs=sorted(jobs); heap=[]; out={}; k=0
    for t in range(1,T+1):
        while k<len(jobs) and jobs[k][0]<=t:
            lo,hi,key=jobs[k]; heappush(heap,(hi,key)); k+=1
        while heap and heap[0][0]<t:heappop(heap)
        if heap:
            hi,key=heappop(heap); out[key]=t
    return out


def windows(ds,ms):
    T=3*len(ds)
    return [(lo,hi,(i,s)) for i,(d,m) in enumerate(zip(ds,ms))
            for s,(lo,hi) in enumerate(((max(1,m-d),min(d,m-1)),(m,m),(m+1,min(T,m+d))))]


def initialize(ds):
    ds=tuple(sorted(ds)); T=3*len(ds); counts=Counter(ds)
    assert sum(Q(c,d) for d,c in counts.items())<=1
    def F(x):return sum(c*min(Q(3),x/d) for d,c in counts.items())
    jobs=[]; groups={}; supports={}; i=0
    for d,c in sorted(counts.items()):
        groups[d]=list(range(i,i+c))
        for j in range(c):
            a=Q(j*d,c); b=Q((j+1)*d,c)
            for k in range(3):
                lo=floor(F(a+k*d))+1; hi=ceil(F(b+k*d))
                assert 1<=lo<=hi<=T
                jobs.append((lo,hi,(i+j,k))); supports[i+j,k]=(lo,hi)
        i+=c
    matching=match_intervals(jobs,T)
    assert len(matching)==T
    ms=tuple(matching[i,1] for i in range(len(ds)))
    for i,d in enumerate(ds):assert floor(F(Q(d)))+1<=ms[i]<=ceil(F(Q(2*d)))
    assert len(set(ms))==len(ds)
    partial={(i,1):m for i,m in enumerate(ms)}; bad_sides=0; robust_sides=0
    for d,ids in groups.items():
        assert all(ms[i]<ms[j] for i,j in zip(ids,ids[1:]))
        fs=[matching[i,0] for i in ids]; ls=[matching[i,2] for i in ids]
        assert max(fs)<min(ms[i] for i in ids) and min(ls)>max(ms[i] for i in ids)
        good_f=all(ms[i]-f<=d for i,f in zip(ids,fs))
        good_l=all(l-ms[i]<=d for i,l in zip(ids,ls))
        robust_f=all(supports[i,1][1]-supports[i,0][0]<=d for i in ids)
        robust_l=all(supports[i,2][1]-supports[i,1][0]<=d for i in ids)
        if F(Q(d)+Q(d,len(ids)))<=d:assert robust_f
        if F(Q(2*d)+Q(d,len(ids)))-F(Q(d))<=d:assert robust_l
        robust_sides+=not robust_f; robust_sides+=not robust_l
        bad_sides+=not good_f; bad_sides+=not good_l
        for i,f in zip(ids,fs if good_f else fs[1:]):partial[i,0]=f
        for i,l in zip(ids if good_l else ids[1:],ls if good_l else ls[:-1]):partial[i,2]=l
    assert T-len(partial)==bad_sides<=robust_sides<=2*len(counts)
    assert len(set(partial.values()))==len(partial)
    ws=windows(ds,ms); valid={k:(a,b) for a,b,k in ws}
    assert all(valid[k][0]<=t<=valid[k][1] for k,t in partial.items())
    rematch=match_intervals(ws,T); D=T-len(rematch)
    assert D<=bad_sides and D==deficiency(ds,ms)
    return ms,D,bad_sides,robust_sides


def profiles(n,cap,minimal=False):
    den=lcm(*range(1,cap+1)); w=[0]+[den//d for d in range(1,cap+1)]
    if not minimal:
        for ds in combinations_with_replacement(range(1,cap+1),n):
            if sum(w[d] for d in ds)<=den:yield ds
    else:
        for pref in combinations_with_replacement(range(1,cap+1),n-1):
            left=den-sum(w[d] for d in pref)
            if left<w[cap]:continue
            d=max(pref[-1],(den+left-1)//left)
            if d>cap:continue
            ds=pref+(d,); s=den-left+w[d]
            if any(x>1 and s-w[x]+w[x-1]<=den for x in set(ds)):continue
            yield ds


def sample(n,rng):
    mode=rng.randrange(3)
    if mode==0:raw=[rng.uniform(.65,1.4)*n for _ in range(n)]
    elif mode==1:raw=[n*2**rng.uniform(-2,2) for _ in range(n)]
    else:
        pool=[rng.uniform(.55,1.6)*n for _ in range(rng.randint(2,min(n,6)))]
        raw=[rng.choice(pool) for _ in range(n)]
    density=sum(1/d for d in raw); scale=density*rng.uniform(1,1.05)
    ds=sorted(max(1,ceil(d*scale)) for d in raw)
    assert sum(Q(1,d) for d in ds)<=1
    return tuple(ds)


def domains(ds):
    F=lambda t:sum(min(Q(3),Q(t,e)) for e in ds)
    return [(floor(F(d))+1,ceil(F(2*d))) for d in ds]


def repair(ds,ms):
    dom=domains(ds); D=deficiency(ds,ms); moves=0
    while D>1:
        occupied=set(ms); best=None
        for i,(d,m,(a,b)) in enumerate(zip(ds,ms,dom)):
            for t in range(a,b+1):
                if t in occupied:continue
                cand=ms[:i]+(t,)+ms[i+1:]; z=deficiency(ds,cand)
                if z<D:best=(z,cand);break
            if best:break
        if not best:
            for i,m in enumerate(ms):
                for j in range(i+1,len(ms)):
                    t=ms[j];a,b=dom[i];c,e=dom[j]
                    if ds[i]==ds[j] or not(a<=t<=b and c<=m<=e):continue
                    cand=ms[:i]+(t,)+ms[i+1:j]+(m,)+ms[j+1:];z=deficiency(ds,cand)
                    if z<D:best=(z,cand);break
                if best:break
        if not best:break
        D,ms=best;moves+=1
    return D,ms,moves


def plateau(ds,ms,rng,limit=20000):
    D=deficiency(ds,ms); n=len(ds); dom=domains(ds)
    for steps in range(1,limit+1):
        i=rng.randrange(n); a,b=dom[i]; t=rng.randint(a,b); m=ms[i]
        if t==m:continue
        if t in ms:
            j=ms.index(t); c,e=dom[j]
            if not c<=m<=e:continue
            x=list(ms);x[j]=m;x[i]=t; x=tuple(x)
        else:x=ms[:i]+(t,)+ms[i+1:]
        z=deficiency(ds,x)
        if z<=D:
            D=z;ms=x
            if D<=1:break
    return D,ms,steps


def run(name,ds_iter,do_repair,rng):
    hist=Counter(); mx=None; count=0; repairs=Counter(); plateau_trials=[]
    for ds in ds_iter:
        ms,D,B,R=initialize(ds); hist[D]+=1; count+=1
        if mx is None or D>mx[0]:mx=(D,ds,ms,B,R)
        if do_repair and D>1:
            z,x,k=repair(ds,ms); repairs[D,z]+=1
            if z>1:
                result,y,steps=plateau(ds,x,rng)
                plateau_trials.append(steps)
                assert result<=1, (ds,x,result)
                assert deficiency(ds,y)==result
                assert all(a<=m<=b for m,(a,b) in zip(y,domains(ds)))
                assert len(set(y))==len(ds)
    print(name,'profiles',count,'hist',dict(sorted(hist.items())),'worst',mx,flush=True)
    if do_repair:
        print('strict repair',dict(sorted(repairs.items())),
              'plateau cases',len(plateau_trials),'max attempts',max(plateau_trials,default=0),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--max-n',type=int,default=5)
    p.add_argument('--random',type=int,default=0);p.add_argument('--min-n',type=int,default=2)
    p.add_argument('--minimal',action='store_true');p.add_argument('--repair',action='store_true');a=p.parse_args()
    prng=Random(283473)
    for n in range(a.min_n,a.max_n+1):run(n,profiles(n,3*n-2,a.minimal),a.repair,prng)
    if a.random:
        rng=Random(621933)
        for n in (10,20,40,80):run('random '+str(n),(sample(n,rng) for _ in range(a.random)),a.repair,prng)
