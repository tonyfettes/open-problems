#!/usr/bin/env python3
"""Focused Section 7.1 checks. Run with --large for the 5.4M-width replay."""
import argparse
from array import array
from fractions import Fraction as F
from random import Random
from wide_horizon_71_allocation import allocate_regions
from check_wide_horizon import solve_conv_pos_k, cumulative_insert


def audit(dl, demands, cal):
    prev = array('I', [0])*len(dl)
    cnt = bytearray(len(dl))
    assert len(cal) == sum(demands)
    for day, tid in enumerate(cal, 1):
        assert 0 <= tid < len(dl)
        assert 0 < day-prev[tid] <= dl[tid], (day, tid, prev[tid], dl[tid])
        prev[tid] = day
        cnt[tid] += 1
    assert cnt == demands


def allocation_trials():
    rng = Random(7122026)
    passed = 0
    for _ in range(1000):
        n = rng.randint(150, 1000)
        cap = rng.randint(2, 5)
        raw = [rng.randint(-3, cap) if rng.randrange(4)==0 else cap for _ in range(n)]
        cuts = sorted([0, n] + [rng.randrange(n+1) for _ in range(3)])
        sizes = [b-a for a,b in zip(cuts,cuts[1:])]
        shifts = [1,1,0,0]
        low = min(raw); Q = max(1,1-low)
        need = sum(m*s+2*cap*Q+cap-low for m,s in zip(sizes,shifts) if m)
        if sum(raw) < need:
            continue
        items = list(enumerate(raw))
        groups = allocate_regions(items,sizes,shifts,cap)
        assert sorted(x for g in groups for x in g) == items
        for g,m,s in zip(groups,sizes,shifts):
            assert len(g) == m
            rows = cumulative_insert([(i,a-s) for i,a in g])
            ranks = [{i:j for j,i in enumerate(r)} for r in rows]
            for i,a in g:
                assert ranks[1][i]-ranks[0][i] <= a-s
                assert ranks[2][i]-ranks[1][i] <= a-s
        passed += 1
    print('allocation trials passed:', passed, flush=True)
    assert passed > 500


def regression(W, large=False):
    V = 113; a = W-V-2; b = 2*V+2
    T = 3*a+2*b; h = W-1; w = h-1; H = h//2
    Bv = 3983*W//2000+1; Bm = 40*W//23+1
    rho = F(a-3,W)+F(3,W+1)+F(2*V,Bv)+F(2,Bm)
    assert rho <= 1 and 2*F(2*W-Bm,Bm)<F(3,10)
    assert 2*Bm>T-2 and 3*Bv<=2*T-2
    assert 2000*Bv>3983*W and 151*W<100*Bm
    assert T-3*W == 111
    if large:
        assert W >= 30000*(T-3*W)+18000*(W-a)
    q = max((max(0,2*w-Bm)+1)//2,5)
    L = H-3-(2*q+1)
    old_cap = 2*(L-V)
    old_demand = -V*((Bv-2*h)//2+1)
    print('profile',W,'old capacity',old_cap,'demand',old_demand,flush=True)
    if large:
        assert old_demand-old_cap == 10744
    dl = [W]*(a-3)+[W+1]*3+[Bm]*2+[Bv]*(2*V)
    demands = bytearray([3])*a+bytearray([2])*b
    cal = solve_conv_pos_k(dl,W,T,list(range(a)),[],[(a+1,a)],
                           list(range(a+2,len(dl))),[],h,1,1,[a])
    audit(dl,demands,cal)
    print('exact mixed dates passed:',T,flush=True)


def synthetic_test(test_type, weaker=False):
    # Isolated layout stress, not a theorem-scale density instance.
    h=12000; W=h-1; k=1; v=3; V=20
    I=9 if test_type==2 else 0
    c=9 if test_type==3 else 0
    a=h-V-v-(2*I+c)//3
    ds=[W]+[h]*(a-1)
    if test_type==1 and not weaker:
        ds[-3:]=[h+2]*3
    if weaker:
        ds[-3:]=[h,h+1,h+2]
    N=list(range(len(ds),len(ds)+I)); ds += [3*h//2+2]*I
    mids=list(range(len(ds),len(ds)+2*v)); ds += [int(1.92*W)]*2+[int(1.96*W)]*2+[int(1.98*W)]*2
    vp=list(range(len(ds),len(ds)+2*V)); ds += [2*h-100]*(2*V-6)+[2*h+4]*6
    ss=list(range(len(ds),len(ds)+c)); ds += [3*h]*c
    T=3*a+2*(I+2*v+2*V)+c
    pairs=[(mids[v+t],mids[t]) for t in range(v)]
    cal=solve_conv_pos_k(ds,W,T,list(range(a)),N,pairs,vp,ss,h,k,test_type,
                          [y for _,y in pairs],weaker=weaker)
    audit(ds,bytearray([3])*a+bytearray([2])*(I+2*v+2*V)+bytearray([1])*c,cal)
    print('isolated test',test_type,'weaker',weaker,'dates',T,flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--large',action='store_true'); args=p.parse_args()
    allocation_trials()
    for t in range(1,5): synthetic_test(t)
    synthetic_test(1,weaker=True)
    regression(60000)
    if args.large: regression(5400000,large=True)
