#!/usr/bin/env python3
"""Exact arithmetic and endpoint checks for the partial 10-Visits proof."""
from fractions import Fraction as F
from functools import lru_cache

C, S = F(53, 60), F(37, 42)
r = F(61, 660)
assert F(69,80)+F(1,84)<S
assert F(17,2)*F(41,420)<F(5,6)
assert F(41,420)-F(1,11)<F(1,20)
assert F(17,420)<F(1,20)
assert F(1,12)-F(1,28)<F(1,20)
assert F(31,3)*F(1,12)<S
assert r-F(1,22)<F(1,20)
assert F(47,5)*r<S
assert F(19,4)*F(11,60)<S
assert F(7,60)-F(1,14)<F(1,20)
assert F(1,3)+F(23,5)*F(7,60)<S
assert F(1,3)+F(1,4)+F(23,5)*(F(7,60)-F(1,19))<S
assert F(7,60)-2*F(1,19)<F(1,20)
assert F(35,2)*F(1,20)<S
assert 4*(C-F(2,3))<S

for p, e_max, cap, ratio in [(2,23,127,F(143,8)), (3,31,63,F(87,6)), (4,39,55,F(79,6))]:
    assert r-F(1,e_max)-F(1,cap)<F(1,20)
    def v(d):
        return (p-1)*(d//8)//p
    computed=max(F(d,v(d)) for d in range(cap+1,cap+1+8*p))
    assert computed==ratio and ratio*(r-F(1,e_max))<S

# Rational exponential tail enclosure: terms start with x**17/17!.
x=F(3,25)
ex=term=F(1)
for i in range(1,17):
    term*=x/i
    ex+=term
upper_ex=ex+(term*x/17)/(1-x/18)
upper_L=(upper_ex-1)/x
assert 2+1/x-upper_L>0
assert (C-F(1,151))*upper_L+(2+1/x)/151<F(999915,1000000)

def search(ds, k=10):
    @lru_cache(None)
    def solve(remaining, countdown):
        if not any(remaining):
            return ()
        for i, amount in enumerate(remaining):
            if not amount:
                continue
            rs=list(remaining)
            rs[i]-=1
            ws=tuple(0 if not rs[j] else ds[j] if j==i else countdown[j]-1
                     for j in range(len(ds)))
            if any(rs[j] and ws[j]<=0 for j in range(len(ds))):
                continue
            answer=solve(tuple(rs),ws)
            if answer is not None:
                return (i,)+answer
        return None
    w=solve((k,)*len(ds),ds)
    if w is not None:
        for j,d in enumerate(ds):
            ts=[0]+[i+1 for i,t in enumerate(w) if t==j]
            assert len(ts)==k+1 and max(b-a for a,b in zip(ts,ts[1:]))<=d
    return w, solve.cache_info().currsize

assert search((3,4,4,20))==(None,3174)
for ds in [(3,4,4,21), (3,4,4,21,40), (2,3,20), (2,3,21,40)]:
    assert search(ds)[0] is not None
print("Exact density bounds, compression ratios, large-minimum bound, and endpoint checks passed.")
