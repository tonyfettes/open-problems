"""Exact regressions for the separated-scale construction. Run without -O."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from check_slow_integer import replay, restore


def check(rates, counts):
    n = len(rates)
    B = 10**6*(2*n+1)
    z = Q(1, B)
    K = round(sum(rates))
    assert min(rates) >= Q(1,100) and max(rates) < 1
    assert abs(sum(rates)-K) <= z**(70+60*n)
    nearest = [w.limit_denominator(n) for w in rates]
    dist = [abs(w-r) for w,r in zip(rates,nearest)]
    delta = z**10
    while any(delta*z**60 <= x < delta for x in dist):
        delta *= z**60
    assert delta >= z**(10+60*n)
    counts['scales skipped'] += (delta < z**10)
    v = [r if x < delta else w for w,r,x in zip(rates,nearest,dist)]
    assert all(abs(w-r) < delta*z**60 for w,r in zip(rates,v))
    blocks = []
    rem = []
    for r, num in Counter(v).items():
        h,m = r.numerator,r.denominator
        blocks += [(h,m)]*(num//m)
        rem.extend([r]*(num%m))
    if not rem:
        nonunit = [(h,m) for h,m in blocks if m>1]
        if not nonunit or all(2*h==m for h,m in nonunit):
            counts['endpoint'] += 1
            assert all(abs(1/w-1/r) < z**8 for w,r in zip(rates,v))
            return
        h,m = max((p for p in nonunit if 2*p[0]!=p[1]),key=lambda p:Q(*p))
        blocks.remove((h,m))
        rem = [Q(h,m)]*m
        mode = 'two' if 2*h>m else 'low'
    else:
        mode = 'low' if max(rem)<=Q(1,2) else 'shift'
    counts[mode] += 1
    w = sorted(rem,reverse=True)
    assert len(w)>=2
    u = delta*z**2
    tau = delta*z**10
    shift = 0
    if mode=='two':
        # Retain the Section 3 construction with the new error scales.
        guards = [(1+u,2+2*u,3),(1+3*u,2+4*u,3)]
        save = u,2*u
        removed = [w.pop(0),w.pop(0)]
    elif mode=='low':
        guards = [(1+u,3,3),(2+delta*z,3,3)]
        save = 0,u
        removed = [w.pop(0),w.pop()]
    else:
        top = w.pop(0)
        near = top > 1-Q(1,4*n)
        counts['near' if near else 'far'] += 1
        cutoff = z**4 if near else delta*z**4
        if not near:
            u = z**3
        prev = top
        for r in w:
            if prev-r > cutoff:
                break
            shift += 1
            prev = r
        guards = [(1+u,2+u,3)]
        save = 0,tau/4
        removed = [top]
    assert w
    p = [(1+delta*z**30)*r for r in w]
    assert max(p)<1
    k = int(sum(p))
    assert k==K-sum(h for h,m in blocks)-1-(mode=='two')
    for i in range(1,len(w)+2):
        a = 1-(sum(p)-k)-(1+Q(i,len(w)+2))*delta*z**25
        assert 0<a<1
        phases = []
        for r in p:
            a = (a+r)%1
            phases.append(a)
        if all(phases):
            break
    assert all(phases)
    assert all(min(a,1-a)>delta/2 for a in phases[:shift])
    trips = list(guards)
    for i,(a,r) in enumerate(zip(phases,p)):
        trips.append([min(3,(a+j)/r+(tau if i<shift else 0)) for j in range(3)])
    left,right = save
    e = delta*z**18
    for i,(h,m) in enumerate(blocks,1):
        b = left+i*delta*z**14
        if m==1:
            counts['unit'] += 1
            trips.append([b,1+b-e,2+b-2*e])
        else:
            # Reuse the residue rule with explicit shift parameters.
            seq = list(restore([(h,m)],delta,left,offset=b-left,step_size=e))
            trips.extend(seq[j:j+3] for j in range(0,len(seq),3))
    centers = removed+w+[Q(h,m) for h,m in blocks for _ in range(m)]
    pool = list(zip(v,rates))
    actual = []
    for r in centers:
        i = next(i for i,(s,_) in enumerate(pool) if s==r)
        actual.append(pool.pop(i)[1])
    assert not pool
    lo,hi = (3*left+right)/4,(left+3*right)/4
    cuts = sorted({Q(0),Q(1),lo,hi,*(x%1 for trip in trips for x in trip)})
    idx = cuts.index(lo),cuts.index(hi)
    eps = delta*z**36
    packed = [(1-(len(cuts)-1)*eps)*x+i*eps for i,x in enumerate(cuts)]
    mp = dict(zip(cuts,packed))
    events = []
    for r, trip in zip(actual,trips):
        dates = [int(x)+mp[x%1] for x in trip]
        assert all(0<=b-a<1/r-delta*z**31 for a,b in zip([0]+dates,dates))
        events += dates
    assert packed[idx[1]]-packed[idx[0]] > delta*z**12
    replay(actual,[],events,packed,idx,K,mode=='two',z,physical_size=(B**40*delta.denominator)**5)


if __name__=='__main__':
    counts = Counter()
    total = 0
    for D in (5,8,11):
        for n in range(2,7):
            for a in combinations_with_replacement(range(1,D),n):
                if sum(a)%D==0:
                    check([Q(i,D) for i in a],counts)
                    total += 1
    for j in (15,90,180,270,360,700,1300):
        e = Q(1,10**j)
        for base in ([Q(2,3)]*3+[Q(1,3)]*3,[Q(3,4)]*4+[Q(1,2)]*2,
                     [Q(1),Q(7,10),Q(7,10),Q(3,5)], [Q(1),Q(1,2),Q(1,2)],
                     [Q(1),Q(1)-e,Q(1,4)+e,Q(3,4)]):
            w = list(base)
            w[0] -= e
            w[-1] += e
            check(w, counts)
            total += 1
    for k in (1,2,3):
        w = []
        for i in range(k):
            e = Q(1,10**(100+480*i))
            w += [Q(2,3)-e,Q(2,3)+e,Q(2,3)]
        check(w+[Q(1,2)]*2,counts)
        total += 1
    assert counts["unit"] and counts["near"] and counts["two"]
    print(total,dict(counts))
