#!/usr/bin/env python3
"""Exact supported-anchor plateau regressions, pivot certificates and reductions.

Run from the repository root; --fast builds a temporary EDF accelerator.
--reproduce also regenerates the original 320 profiles and their strict stalls.
"""
import argparse
from collections import deque
import ctypes
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
from random import Random
import subprocess
import tempfile

from hall_exchange_check import canonical, deficiency as python_score, windows
import check_hall_stratified_initialization as strata

HERE = Path(__file__).resolve().parent
score = python_score


@lru_cache(None)
def domains(ds):
    return tuple(strata.domains(ds))


def valid(ds, ms):
    return (len(ds) == len(ms) == len(set(ms)) and
            sum(Q(1,d) for d in ds) <= 1 and
            all(a <= m <= b for m,(a,b) in zip(ms,domains(ds))))


def neighbors(ds, ms, swaps=True):
    dom = domains(ds)
    used = set(ms)
    for i,(d,m,(a,b)) in enumerate(zip(ds,ms,dom)):
        for t in range(a,b+1):
            if t not in used:
                yield canonical(ds,ms[:i]+(t,)+ms[i+1:])
        if swaps:
            for j in range(i+1,len(ds)):
                t=ms[j]; c,e=dom[j]
                if d != ds[j] and a<=t<=b and c<=m<=e:
                    yield canonical(ds,ms[:i]+(t,)+ms[i+1:j]+(m,)+ms[j+1:])


def hall_table(ds, ms):
    """All overloads in O(T^2), independently of the EDF algorithm."""
    T=3*len(ds)
    h=[[0]*(T+2) for _ in range(T+2)]
    for l,r in windows(ds,ms):
        assert l<=r
        h[l][r]+=1
    for a in range(T,0,-1):
        for b in range(1,T+1):
            h[a][b]+=h[a+1][b]+h[a][b-1]-h[a+1][b-1]
    for a in range(1,T+1):
        for b in range(a,T+1):
            h[a][b]-=b-a+1
    return h


def core(ds,ms):
    """Alternating reachability from all unmatched jobs."""
    T=3*len(ds)
    w=dict(enumerate(windows(ds,ms)))
    match=strata.match_intervals([(l,r,i) for i,(l,r) in w.items()],T)
    rev={t:i for i,t in match.items()}
    q=deque(set(w)-set(match)); jobs=set(q); dates=set()
    while q:
        l,r=w[q.popleft()]
        for t in range(l,r+1):
            if t in dates:continue
            dates.add(t)
            assert t in rev
            i=rev[t]
            if i not in jobs:
                jobs.add(i);q.append(i)
    return dates


def pivots(ds,ms):
    T=3*len(ds);h=hall_table(ds,ms);f=[0]*(T+1);g=[0]*(T+2)
    for b in range(1,T+1):
        f[b]=max(f[b-1],max(f[a-1]+h[a][b] for a in range(1,b+1)))
    for a in range(T,0,-1):
        g[a]=max(g[a+1],max(g[b+1]+h[a][b] for b in range(a,T+1)))
    D=f[T]
    assert D==g[1]==python_score(ds,ms)==score(ds,ms)
    left=[a for a in range(1,T+1) for _ in range(g[a]-g[a+1])]
    right=[b for b in range(1,T+1) for _ in range(f[b]-f[b-1])]
    K=core(ds,ms)
    for p in (left,right):
        assert len(p)==D and set(p)<=K
        assert all(sum(a<=x<=b for x in p)>=h[a][b]
                   for a in range(1,T+1) for b in range(a,T+1))
        for a in sorted(K):
            if a-1 in K:continue
            b=a
            while b+1 in K:b+=1
            assert sum(a<=x<=b for x in p)==h[a][b]>0
    return left,right


def apply_move(ds,ms,move):
    old,new=map(lambda x:{tuple(p) for p in x},move)
    state=set(zip(ds,ms))
    assert old<=state and not new&state
    assert len(old)==len(new) in (1,2)
    assert sorted(d for d,t in old)==sorted(d for d,t in new)
    if len(old)==2:
        assert sorted(t for d,t in old)==sorted(t for d,t in new)
    target=sorted((state-old)|new)
    assert tuple(d for d,t in target)==ds
    y=tuple(t for d,t in target)
    assert valid(ds,y)
    return y


def replay(ds,ms,chain,goal=1):
    D=python_score(ds,ms);old=D
    for move in chain:
        ms=apply_move(ds,ms,move)
        z=python_score(ds,ms)
        assert score(ds,ms)==z<=old
        old=z
    assert old<=goal
    return ms


def stuck(ds,ms,D):
    assert valid(ds,ms) and python_score(ds,ms)==score(ds,ms)==D
    ns=set(neighbors(ds,ms));same=[]
    for y in ns:
        z=score(ds,y)
        assert z>=D
        if z==D:same.append(y)
    return ns,same


def metric(ds,ms,key):
    if key=='core':return len(core(ds,ms))
    if key=='anchor_sum':return sum(ms)
    left,right=pivots(ds,ms);a,b=sum(left),sum(right)
    return {'left':a,'neg_left':-a,'right':b,'neg_right':-b,
            'spread':b-a,'neg_spread':a-b}[key]


def verify(data, exhaustive=True, all_reductions=False):
    for c in data['original']:
        ds,ms=tuple(c['ds']),tuple(c['ms']);D=c['D']
        stuck(ds,ms,D)
        assert pivots(ds,ms)==tuple(c['pivots'])
        replay(ds,ms,c['moves'])
        print('original',c['n'],c['index'],'D',D,'chain',len(c['moves']),flush=True)
    for c in data['reduced']:
        parent=next(o for o in data['original'] if (o['n'],o['index'])==(c['n'],c['index']))
        ds,ms=tuple(parent['ds']),tuple(parent['ms']);D=parent['D']
        for i,removed,deadlines in c['ops']:
            # The stored operation removes three distinct dates including the
            # deleted anchor, then compresses remaining dates and rescales d.
            assert len(set(removed))==3 and ms[i] in removed
            assert all(1<=t<=3*len(ds) for t in removed)
            assert not (set(ms)-{ms[i]})&set(removed)
            ms=tuple(m-sum(t<m for t in removed) for j,m in enumerate(ms) if j!=i)
            ds=tuple(deadlines)
            assert tuple(sorted(ds))==ds and valid(ds,ms)
            ms=canonical(ds,ms)
            assert score(ds,ms)==D
            # Every intermediate reduction must retain strict stagnation.
            if all_reductions:stuck(ds,ms,D)
        assert ds==tuple(c['ds']) and ms==tuple(c['ms'])
        stuck(ds,ms,D);pivots(ds,ms);replay(ds,ms,c['moves'],D-1)
        print('reduced',c['n'],c['index'],'->',len(ds),'D',D,flush=True)
    for key,c in data['potentials'].items():
        ds,ms=tuple(c['ds']),tuple(c['ms']);ns,same=stuck(ds,ms,c['D'])
        assert len(same)==c['safe']
        v=metric(ds,ms,key);assert v==c['value']
        assert all(metric(ds,y,key)>=v for y in same)
        if 'moves' in c:replay(ds,ms,c['moves'],c['D']-1)
        print('potential',key,'fails',len(ds),'D',c['D'],flush=True)
    c=data['barrier'];ds,ms=tuple(c['ds']),tuple(c['ms']);D=c['D']
    ns,same=stuck(ds,ms,D)
    assert len(ns)==c['neighbors'] and len(same)==c['safe']
    # Do not restrict the first or second step to the core. Enumerate all
    # supported relocations and cross-deadline swaps, including long jumps.
    if exhaustive:
        for y in same:
            assert all(score(ds,z)>=D for z in neighbors(ds,y))
        print('two-step barrier verified',len(ns),len(same),flush=True)
    replay(ds,ms,c['moves'])


def reproduce(data):
    expected={(c['n'],c['index']):c for c in data['original']}
    seen=set();rng=Random(621933);prng=Random(283473)
    # Reuse upstream code, preserving its label order and RNG consumption.
    strata.deficiency=score
    for n in (10,20,40,80):
        for j in range(80):
            ds=strata.sample(n,rng);m,D,*_=strata.initialize(ds)
            if D<=1:continue
            z,x,k=strata.repair(ds,m)
            if z<=1:continue
            c=expected[n,j];seen.add((n,j))
            assert ds==tuple(c['ds']) and m==tuple(c['initial']) and D==c['initial_D']
            assert z==c['D'] and canonical(ds,x)==tuple(c['ms']) and k==c['strict_moves']
            result,y,steps=strata.plateau(ds,x,prng)
            assert result<=1 and steps==c['random_attempts']
    assert seen==set(expected)
    print('all 320 profiles / 12 strict stalls reproduced',flush=True)


def install_fast(tmp):
    global score
    libpath=Path(tmp)/'hall.so'
    subprocess.run(['c++','-O3','-std=c++17','-shared','-fPIC',str(HERE/'hall_supported_exchange_fast.cpp'),'-o',str(libpath)],check=True)
    lib=ctypes.CDLL(str(libpath));fn=lib.score
    ptr=ctypes.POINTER(ctypes.c_int);fn.argtypes=[ctypes.c_int,ptr,ptr];fn.restype=ctypes.c_int
    @lru_cache(maxsize=4096)
    def arr(ds):return (ctypes.c_int*len(ds))(*ds)
    def fast(ds,ms):return fn(len(ds),arr(ds),(ctypes.c_int*len(ms))(*ms))
    score=fast


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--fast',action='store_true')
    p.add_argument('--reproduce',action='store_true')
    p.add_argument('--quick',action='store_true',help='skip full two-layer check')
    p.add_argument('--all-reductions',action='store_true',help='also enumerate each intermediate reduction neighborhood')
    args=p.parse_args();data=json.loads((HERE.parents[1]/'data'/'hall_exchange'/'hall_supported_exchange_cases.json').read_text())
    with tempfile.TemporaryDirectory() as tmp:
        if args.fast:install_fast(tmp)
        verify(data,not args.quick,args.all_reductions)
        if args.reproduce:reproduce(data)
