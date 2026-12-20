#!/usr/bin/env python3
"""Exact breakpoint audit for the two homogeneous Section 7.1 regressions.

This is an independent count-level realization of first crossing. It checks
first dates and both gaps of every ordinary column by checking the endpoints
of intervals on which the rank maps are affine, and checks every virtual and
converted date explicitly. No calendar of size O(W) is allocated.
"""
from bisect import bisect_left
from fractions import Fraction as F


def audit_profile(W,V,Bv,Bm):
    a=W-V-2; b=2*V+2; T=3*a+2*b; h=W-1; w=h-1; H=h//2
    e=T-3*W; p=W-a; A=4
    assert W>=30000*e+18000*p
    assert F(a-3,W)+F(3,W+1)+F(2*V,Bv)+F(2,Bm)<=1
    assert 2*F(2*W-Bm,Bm)<F(3,10)
    assert 2*Bm>T-2 and 3*Bv<=2*T-2 and 2000*Bv>3983*W
    assert 151*W<100*Bm<=100*Bv
    # Exact core counts, r=2, G=2, strong Test 1 at k'=1 only.
    assert 3*(W+1)<=2*T-2 and 2*(W+1)<=T-2
    assert 3*Bm<=2*T-2 and 2*Bv>T-2
    assert (T-V-1)==3*h
    assert 3*(W+1)>0 and W+1==h+2 and Bv<2*h+4
    q1=max((max(0,2*w-Bm)+1)//2,5); B=2*q1
    L=H-3-(B+1); R=w-H
    raw=(Bv-2*h)//2+1; assert raw<0
    oldcap=2*(L-V); olddemand=-V*raw
    assert olddemand>oldcap
    gl=max(0,T-Bv-w-3-1); gr=max(0,2*w-Bv,w-W)
    # Three terminal ordinary labels and one retirement removed. All other
    # ordinary raw allowances are exactly 2; virtual raw allowances identical.
    M=a-4-gl-gr; neg=V
    sizes=[B,L-gl,R-gr]; shifts=[1,0,0]
    assert M+neg==sum(sizes)
    Q=1-raw; target=2*A*Q; overshoot=A-raw
    assert 2*M+raw*neg>=sum(n*s+target+overshoot for n,s in zip(sizes,shifts))
    groups=[]
    for n,s in zip(sizes,shifts):
        r=min(n,neg); m=n-r
        S=2*m+raw*r
        # Swap lowest selected with highest unselected until first crossing
        # or until the selected group is stationary.
        while r and S<n*s+target:
            assert M>m
            r-=1; m+=1; S+=2-raw
        groups.append((m,r,s)); M-=m; neg-=r
    assert M==neg==0
    # In active coordinates, first row starts after 3 retired dates.
    # For a block with one converted pair, insertion happens at old rank
    # 2q1/q1/0 in the three rows. Other regions have no insertion.
    block_m,block_r,_=groups[0]; left_m,left_r,_=groups[1]; right_m,right_r,_=groups[2]
    assert block_m+block_r==B and left_m+left_r==L-gl and right_m+right_r==R-gr
    seen_virtual=0; checked_intervals=0

    def region(m,r,s,start,special=False):
        nonlocal seen_virtual,checked_intervals
        cap=2-s; demand=s-raw
        if r:
            assert m>=2*demand
            delta=cap*(2*demand-1)-demand+1
            cuts=[(delta+i*demand+cap-1)//cap for i in range(1,r+1)]
            assert 2*demand<=cuts[0]<=cuts[-1]<=m
        else:
            cuts=[]
        phases=[[c-j*demand for c in cuts] for j in range(3)]
        def inserted(rank,j):
            return rank + (int(rank>(B,q1,0)[j]) if special else 0)
        def ord_pos(i,j):
            return start+j*w+inserted(i+bisect_left(phases[j],i),j)
        # Each rank changes by +1 per ordinal between successive cuts;
        # when a special insertion is crossed, split once more at the
        # corresponding ordinary ordinal, found by binary search.
        bp={1,m+1}
        for j in range(3):
            bp.update(c+1 for c in phases[j] if 1<=c+1<=m+1)
            if special:
                cut=(B,q1,0)[j]; lo,hi=1,m+1
                while lo<hi:
                    mid=(lo+hi)//2
                    if mid+bisect_left(phases[j],mid)>cut: hi=mid
                    else: lo=mid+1
                bp.add(lo)
        ordered=sorted(bp)
        for lo,hi in zip(ordered,ordered[1:]):
            if lo>=hi: continue
            checked_intervals+=1
            for i in {lo,hi-1}:
                dates=[ord_pos(i,j) for j in range(3)]
                assert 0<dates[0]<=W and 0<dates[1]-dates[0]<=W and 0<dates[2]-dates[1]<=W,(i,dates)
        # All virtual labels have the same deadlines, so T is a safe upper
        # bound for each tail date regardless of equal-deadline tie order.
        for i in range(r):
            dates=[start+j*w+inserted(phases[j][i]+i+1,j) for j in range(3)]
            assert 0<dates[0]<=Bv and 0<dates[2]-dates[0]<=Bv
            assert 0<dates[1]<=Bv and T-dates[1]<=Bv
            seen_virtual+=1
    # `start` is the absolute date immediately before the region in row one.
    region(left_m,left_r,0,3+gl)
    region(block_m,block_r,1,H-(B+1),True)
    region(right_m,right_r,0,H)
    assert seen_virtual==V
    # Global stationary reserves, retirement, and terminal columns.
    for first,last in [(4,3+gl),(w-gr+1,w)]:
        if first<=last: assert last<=W and w<=W
    assert 3<=W
    assert w+3<=W+1 and w<=W+1
    # Converted X uses the end of the block in row one and the start in row3.
    X=(H,2*w+H-B); Y=w+H-q1
    assert 0<X[0]<=Bm and 0<X[1]-X[0]<=Bm
    assert 0<Y<=Bm and T-Y<=Bm
    # Row lengths plus all tail dates account for all retained visits.
    assert (w+3)+w+w+V+1==T
    print(f'W={W:,}: old cap={oldcap:,}, demand={olddemand:,}, deficit={olddemand-oldcap:,}; '
          f'virtual split (block,left,right)={[g[1] for g in groups]}; '
          f'{checked_intervals} affine ordinal intervals + {V} virtuals + converted dates verified')


if __name__=='__main__':
    W=5_400_000
    audit_profile(W,113,3983*W//2000+1,40*W//23+1)
    audit_profile(60_000_000,226,119_491_200,115_800_000)
