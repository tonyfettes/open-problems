"""Exact checks of the nonintegral construction, independent of the carry code.
Run python3 -B check_single_band_radius.py without -O.
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from random import Random


def audit_full_lattices(p, a, origin, b, q, y, k, z, counts):
    """Compare (2) with direct enumeration, including unselected dates."""
    shifts = [q if i < b else 0 for i in range(len(p))]
    # Negative indices are negative dates. j>=4 gives a date above 3.
    dates = sorted((x+d+j)/r for r,x,d in zip(p,a,shifts) for j in range(4))
    # Right limits at every full-lattice event and the two proof boundaries.
    cuts = {Q(0), y, z**70/2, *(x%1 for x in dates if x<3)}
    for t in cuts:
        for row in (0,1):
            s = row+t
            top = (s*p[0]-origin-q)//1
            last = (s*p[-1]-a[-1])//1
            terms = [((s*p[i+1]-a[i]-shifts[i+1])//1
                      - (s*p[i]-a[i]-shifts[i])//1)
                     for i in range(len(p)-1)]
            assert max(terms)<=0 and last>=-1
            full = bisect_right(dates,s+1)-bisect_right(dates,s)
            assert full==k+top-last+sum(terms)
            assert top<=row-1+(t>=y) and full<=k+row+(t>=y)
            counts['full windows'] += 1


def audit_reflection(counts):
    """Check the shared integer branch and both endpoint transfers."""
    from check_slow_shared import check as shared_check, stats
    for C in (3,100):
        for ordinary in (0,1,5):
            for head,kind in (([Q(3,2)]*3,'retire'),([Q(5,3),Q(5,2)],'high'),
                              ([Q(2)]*2,'twice'),([],'empty')):
                p = len(head)+ordinary
                if p<2:
                    continue
                A = 10**6*(2*p+C+1)
                z = Q(1,A)
                actual = head+[1-z**160*(1-z)]*ordinary
                shadow = [1+max(abs(x-1),z**161) for x in actual]
                w = [1/x for x in shadow]
                assert sum(abs(x-1) for x in actual)<=C
                assert sum(x>1 for x in actual)<=C
                assert abs(sum(w)-round(sum(w)))<=z**70
                endpoint = kind in ('twice','empty')
                branch = 'endpoint' if endpoint else kind
                before = stats[branch]
                shared_check(w,C=C+p)
                assert stats[branch]==before+1
                if endpoint:
                    assert actual[:len(head)]==shadow[:len(head)]
                    tol = Q(1,1000) if not head else Q(1,2*10**11*(C+3*p+15)**2)
                    assert max([0]+[abs(x-1) for x in actual[len(head):]])<tol
                else:
                    # Compare one fixed box with the actual input, and its
                    # expansion at the true cap with the validated expansion.
                    L = A**235
                    for x,r in zip(actual,shadow):
                        assert abs(x-r)<z**77/2
                        assert z**77+Q(C,L)<=z**77+Q(C+p,L)<2*z**77
                counts['transfer '+kind] += 1


def check(weights, counts, cap=None, perturb=False):
    w = sorted(weights, reverse=True)
    n = len(w)
    C = n if cap is None else cap
    B = 10**6*(n+C+1)
    z = Q(1,B)
    assert 2 <= n <= C and Q(1,100) <= w[-1] <= w[0] <= 1
    R = sum(w)
    k = int(R)
    v = 1-(R-k)
    assert min(v,1-v) >= z**70
    p = [x*(1+z**154) for x in w]
    assert int(sum(p)) == k
    assert C>=n and 2*z**160+z**161 < z**156
    y = v+z**152
    for j in range(1,n+2):
        eps = (1+Q(j,n+2))*z**154
        origin = 1-(sum(p)-k)-eps
        a = []
        t = origin
        for r in p:
            t = (t+r)%1
            a.append(t)
        if all(a):
            break
    assert all(a) and a[-1]==1-eps and 0<origin<1
    b = 0
    if 1-w[0] < z**74:
        b = 1
        while b<n and w[b-1]-w[b]<=z**75:
            b += 1
        assert b<n
        assert all(z**70/2<x<1-z**70/2 for x in a[:b])
    counts['translated' if b else 'unshifted'] += 1
    counts['max block'] = max(counts['max block'],b)
    counts['trial above one'] += int(p[0]>1)
    counts['floor zero'] += int(k==0)
    q = z**150 if b else 0
    assert origin+q-y*p[0] > z**151
    assert (1+y)*p[0]-origin-q<1 and 2*p[0]-origin-q<2
    audit_full_lattices(p,a,origin,b,q,y,k,z,counts)
    trips = []
    for i,(r,x) in enumerate(zip(p,a)):
        phase = x+(q if i<b else 0)
        assert 0<phase<1
        trips.append([min(Q(3),(phase+h)/r) for h in range(3)])
    dates = sorted(t for row in trips for t in row)
    assert bisect_right(dates,1)<=k
    cuts = sorted({Q(0),Q(1),y,*(t%1 for t in dates)})
    # Right limits on all open runs. Count actual points without telescope.
    for t in cuts[:-1]:
        g = k+(t>=y)
        assert bisect_right(dates,t+1)-bisect_right(dates,t)<=g
        assert bisect_right(dates,t+2)-bisect_right(dates,t+1)<=g+1
    spacing = z**159
    new = [(1-(len(cuts)-1)*spacing)*x+i*spacing for i,x in enumerate(cuts)]
    mp = dict(zip(cuts,new))
    assert len(cuts)<B and min(b-a for a,b in zip(new,new[1:]))>=spacing
    # Smallest ratios for waits, largest for the two budget tests.
    box = 2*z**156
    min_ratios = [1/x-box for x in w]
    worst = sum(1/(1/x+box) for x in w)
    assert worst-(k+1-mp[y]) > z**153 and worst-k>z**71
    if perturb:
        assert all(x>1-3*z**160 for x in w[:1])
        assert min_ratios[0] < 1-z**160
        counts['fast perturbation'] += 1
    events = []
    for i,(beta,row) in enumerate(zip(min_ratios,trips)):
        packed = [int(x)+mp[x%1] for x in row]
        assert all(0<=r-l<beta-z**155 for l,r in zip([0]+packed,packed))
        events.extend((x,i) for x in packed)
    events.sort()
    N = B**505
    M = N-n
    J = 20*(n+2)
    cap_bound = C+2*J+10
    F = 10**9*(cap_bound+1)**4*B**483
    assert 2*F*(J+1)<B**500 and 2*F*(J+1)*(C+2)<N
    assert F*(J+1)*(B**5+C+2)<N and F*(J+1)**3<N
    assert C*B**156<N
    # Compressed physical calendar. Count every intervening fixed slot.
    # All free labels in the same run have the same rank-to-rank gaps.
    ranks = [int(x*(M-1)) for x in new]
    starts = []
    slots = [[] for _ in w]
    day = 2
    pos = 0
    for row in range(3):
        if row==1:
            day += 1
            assert day-2<=M+k
        starts.append([])
        for j,x in enumerate(new[:-1]):
            while pos<len(events) and events[pos][0]<=row+x:
                day += 1
                slots[events[pos][1]].append(day)
                pos += 1
            starts[row].append(day+1)
            assert ranks[j+1]>ranks[j]
            day += ranks[j+1]-ranks[j]
        if row==0:
            assert day<=M+k+1
    for _,i in events[pos:]:
        day += 1
        slots[i].append(day)
    assert day==3*N
    for beta,ds in zip(min_ratios,slots):
        assert len(ds)==3
        assert all(0<r-l<=int(beta*N) for l,r in zip([0]+ds,ds))
    for x,(r,s,t) in zip(new,zip(*starts)):
        assert max(s-r,t-s)<=M+k+(x>=mp[y])
    counts['profiles'] += 1


def run():
    counts = Counter()
    for m in (4,6):
        for n in range(2,6):
            for xs in combinations_with_replacement(range(1,m+1),n):
                if sum(xs)%m:
                    check([Q(x,m) for x in xs],counts)
    rng = Random(129038)
    for _ in range(60):
        n = rng.randrange(2,13)
        w = [Q(rng.randrange(1,101),100) for _ in range(n)]
        if sum(w).denominator>1:
            check(w,counts,cap=n+1000)
    for n in (2,3,7,20):
        C = n+137
        z = Q(1,10**6*(n+C+1))
        for sign in (-1,1):
            for mult in (1,1+z,2):
                # Two-sided seams of the mass strips, with a near-unit plateau.
                w = [1-z**161]*(n-1)
                w.append(1-mult*z**70+sum(1-x for x in w))
                if sign>0:
                    w = [1-z**161]*(n-2)+[Q(2,5),Q(3,5)+mult*z**70+(n-2)*z**161]
                check(w,counts,C,perturb=(sign<0 or n>2))
        for i in (-1,0,1):
            for j in (-1,0,1):
                top = 1-z**74*(1+i*z)
                gap = z**75*(1+j*z)
                check([top-h*gap for h in range(n-1)]+[Q(1,100)],counts,C)
    # Nearly vanishing fractional part at the edge of the translation test.
    for i in (-1,0,1):
        z = Q(1,10**6*7)
        w = 1-z**74*(1+i*z)
        for v in (z**70,1-z**70):
            check([w,Q(1,2),Q(3,2)-v-w] if v< Q(1,2) else
                  [w,Q(1,2),Q(5,2)-v-w],counts)
    # Reflect a whole mixed prefix in deviation order. Keep the original
    # integer cap in mind: only the true slow coordinates count toward it.
    for size in (4,8,16):
        for c in (2,7,100):
            B = 10**6*(2*size+c+1)
            z = Q(1,B)
            for sign in (-1,1):
                base = [Q(3,2),Q(5,4)]
                alpha = base+[1-z**160*(1-z)]*(size-3)+[Q(1)]
                if sign<0:
                    alpha[1] = 1+z**165
                alpha.sort(key=lambda x:-abs(x-1))
                shadow = [1+max(abs(x-1),z**161) for x in alpha]
                assert all(abs(x-y)<z**156 for x,y in zip(alpha,shadow))
                assert sum(x>1 for x in alpha)<=c
                check([1/x for x in shadow],counts,c+size,perturb=True)
                counts['reflected profiles'] += 1
    assert counts['translated'] and counts['unshifted'] and counts['trial above one']
    audit_reflection(counts)
    print(dict(counts))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    run()
