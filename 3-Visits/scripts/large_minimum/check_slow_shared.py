"""Standalone exact tests for slow_shared_radius.md. Run with Python 3.10+ without -O."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from random import Random

half = Q(1, 2)
stats = Counter()


def lattice(xs, k, z):
    p = [x*(1+z**60) for x in xs]
    assert p and max(p) < 1 and int(sum(p)) == k
    for i in range(1, len(p)+2):
        eta = (1+Q(i,len(p)+2))*z**52
        o = 1-(sum(p)-k)-eta
        a = []
        t = o
        for r in p:
            t = (t+r) % 1
            a.append(t)
        if min(a) >= z**55:
            assert 0 < o < 1 and a[-1] == 1-eta
            return p, a
    raise AssertionError('origin')


def grid(h, xs, b, e):
    m = len(xs)
    assert half <= Q(h,m) < 1
    triples = [[] for _ in xs]
    for i in range(3*h):
        j = i % h
        pos = (j*pow(m-h,-1,h)) % h if h>1 else 0
        if i == 2*h:
            pos = h
        triples[i % m].append(b + Q(i,h) - pos*e)
    return [(x,t+[Q(3)]*(3-len(t))) for x,t in zip(xs,triples)]


def check_windows(trips, target, retired, common, second=None):
    """Count direct unit-window contributions between all cuts before packing."""
    from bisect import bisect_left, bisect_right
    dates = sorted(v for _,t in trips for v in t)
    assert bisect_left(dates,1) <= target-1-int(retired)
    cuts = {Q(0),Q(1),*common,*(v%1 for v in dates)}
    if second:
        cuts.update(second)
    cuts = sorted(cuts)
    for a,b in zip(cuts,cuts[1:]):
        # All event phases are cuts. Use the right limit at a.
        first = bisect_right(dates,1+a)-bisect_right(dates,a)
        last = bisect_right(dates,2+a)-bisect_right(dates,1+a)
        saving = common[0] <= a < common[1]
        assert first <= target+int(retired)-saving
        assert last <= target+1-int(saving or bool(second and second[0]<=a<second[1]))


def check(values, C=None):
    n = len(values)
    B = 10**6*(n+(C or n)+1)
    z = Q(1,B)
    K = round(sum(values))
    assert n >= 2 and min(values)>=Q(1,100) and max(values)<1
    assert abs(sum(values)-K) <= z**70
    units = [x for x in values if 1-x < z**40]
    if units:
        stats['has units'] += 1
    xs = sorted((x for x in values if 1-x >= z**40),reverse=True)
    target = K-len(units)
    groups = []
    removed = 0
    while True:
        D = sum(xs)-target
        assert -3*z**52 <= D < z**39
        if not xs or (xs[0]<=half+z**16 and xs[-1]>=half-z**12):
            assert len(xs)%2==0 and target==len(xs)//2
            if not groups:
                assert all(abs(1/x-2)<5*z**12 for x in xs)
                assert all(1/x-1<2*z**40 for x in units)
                stats['endpoint'] += 1
                return
            groups.extend((1,xs[i:i+2]) for i in range(0,len(xs),2))
            h, base = groups.pop(0)
            m = len(base)
            u = z**4
            guard = [(base[0],[1+u,2+2*u,Q(3)]),(base[1],[1+3*u,2+4*u,Q(3)])]
            r = Q(h,m)+z**8
            rate = (m-2)*r
            assert h-2 < rate < h-1
            # First grid date at (1+{rate})/(2*rate).
            origin = (1+rate-int(rate))/2
            for i,x in enumerate(base[2:]):
                guard.append((x,[min(Q(3),(origin+i+j*(m-2))/rate) for j in range(3)]))
            mode = 'retire'
            break
        assert len(xs)>=2
        w = xs[0]
        if w<=half+z**16:
            u = z**14
            guard = [(w,[1+u,Q(3),Q(3)]),(xs[-1],[2+z**13,Q(3),Q(3)])]
            rest = xs[1:-1]
            p,a = lattice(rest,target-1,z)
            b,q = 1,0
            mode = 'low'
        else:
            near = w > 1-Q(1,4*n)
            assert not (near and groups)
            u = z**42 if near else z**4
            g = z**4 if near else z**30
            mode = 'near' if near else 'high'
            b = 1
            while b<len(xs) and xs[b-1]-xs[b]<=g:
                b += 1
            rest = xs[1:]
            p,a = lattice(rest,target-1,z)
            eps = 1-a[-1]
            q = D+z**46
            assert 0 < q < 2*z**39
            hit = next((j for j in range(2,b+1) if a[j-2]+q>=1-z**48),None)
            if hit is not None:
                assert not near
                mass = sum(xs[:hit])
                tail_error = eps + z**60*sum(xs[hit:])
                total = (mass-D-tail_error)//1 + 1
                assert total == round(mass)
                assert D+total-mass == 1-a[hit-2]-tail_error
                r = Q(total,hit)
                assert half<r<1 and all(abs(x-r)<z**29 for x in xs[:hit])
                assert -3*z**52 <= D+total-mass <= D+2*z**46
                m = r.denominator
                for i in range(0,hit,m):
                    groups.append((r.numerator,xs[i:i+m]))
                xs = xs[hit:]
                target -= total
                removed += 1
                continue
            assert b<len(xs)
            guard = [(w,[1+u,2+2*u,Q(3)])]
            if b>1:
                stats['translated'] += 1
        for i,(x,r,t) in enumerate(zip(rest,p,a)):
            v = t+(q if i<b-1 else 0)
            guard.append((x,[min(Q(3),(v+j)/r) for j in range(3)]))
        break
    stats[mode] += 1
    stats['max consecutive removals'] = max(stats['max consecutive removals'],removed)
    if groups:
        stats['restored into '+mode] += 1
    retired = mode=='retire'
    left,width = (u,u) if retired else (Q(0),z**56)
    base_target = K-len(units)-sum(h for h,_ in groups)
    check_windows(guard,base_target,retired,(left,left+width),(u,2*u))
    for i,x in enumerate(units,1):
        b = left+i*z**59
        guard.append((x,[b,1+b-z**63,2+b-2*z**63]))
    for i,(h,group) in enumerate(groups,1):
        step,eps = (z**6,z**9) if retired else (z**18,z**22)
        guard.extend(grid(h,group,u+i*step,eps))
    assert Counter(values)==Counter(x for x,_ in guard)
    lo,hi = left+width/4,left+3*width/4
    check_windows(guard,K,retired,(lo,hi))
    cuts = sorted({lo,hi,Q(0),Q(1),*(v%1 for _,t in guard for v in t)})
    new = [(1-(len(cuts)-1)*z**69)*x+i*z**69 for i,x in enumerate(cuts)]
    mp = dict(zip(cuts,new))
    assert len(cuts)<B and mp[hi]-mp[lo]>z**57
    events = []
    for i,(x,t) in enumerate(guard):
        moved = [int(v)+mp[v%1] for v in t]
        assert len(moved)==3
        assert all(0<=r-l<1/x-z**64 for l,r in zip([0]+moved,moved))
        events.extend((v,i) for v in moved)
    # Integer replay at the actual lifting threshold. Compare whole
    # same-rank runs using their start days, without enumerating physical days.
    N = B**235
    M = N-n
    count = M-1
    day = 3 if retired else 2
    starts = []
    visits = [[] for _ in guard]
    events.sort()
    k = 0
    for row in range(3):
        if row==1 and not retired:
            day += 1
            assert day-2 <= M+K
        starts.append([])
        for a,b in zip(new,new[1:]):
            while k<len(events) and events[k][0]<=row+a:
                day += 1
                visits[events[k][1]].append(day)
                k += 1
            starts[-1].append(day+1)
            size = int(b*count)-int(a*count)
            assert size>0
            day += size
        if row==0:
            assert day<=M+K
    for _,i in events[k:]:
        day += 1
        visits[i].append(day)
    assert day==3*N
    for (x,_),t in zip(guard,visits):
        assert all(0<r-l<=N//x for l,r in zip([0]+t,t))
    for j,(a,b,c) in enumerate(zip(*starts)):
        assert max(b-a,c-b)<=M+K-(mp[lo]<=new[j]<mp[hi]),(values,mode,j)


def profiles():
    for den in (5,8,11):
        for n in range(2,7):
            for t in combinations_with_replacement(range(1,den),n):
                if sum(t)%den==0:
                    yield [Q(i,den) for i in t]
    rng = Random(20261230)
    for _ in range(200):
        t = [rng.randrange(1,100) for _ in range(rng.randrange(2,13))]
        if sum(t)%100:
            t.append(-sum(t)%100)
        yield [Q(i,100) for i in t]
    for tail in ([],[half]*2,[Q(2,5),Q(2,5),Q(1,5)],
                 [Q(7,10)]*2+[Q(3,5)],[Q(9,10),Q(3,5),half]):
        for sign in (-1,0,1):
            for e in (32,47,54,80):
                xs = [Q(4,5)]*5+[Q(3,4)]*4+[Q(2,3)]*3+tail
                z = Q(1,10**6*(2*len(xs)+1))
                for i,j in ((0,4),(5,8),(9,11)):
                    xs[i] += z**e
                    xs[j] -= z**e
                xs[0] += sign*z**70
                yield xs
    for e in (41,46,48,51,53,71):
        for tail in ([Q(1,3)]*3,[Q(7,10),Q(3,10)],[half]*2,[]):
            xs = [Q(1)]*3+[Q(4,5)]*5+[Q(2,3)]*3+tail
            z = Q(1,10**6*(2*len(xs)+1))
            for i in range(3):
                xs[i] -= z**e
            xs[-1] += 3*z**e
            yield xs
        for units in (0,1,4):
            xs = [Q(1)]*(units+2)+[Q(3,5),Q(2,5)]
            z = Q(1,10**6*(2*len(xs)+1))
            for i in range(units):
                xs[i] -= z**e
            xs[units] -= z**40
            xs[units+1] -= 2*z**40
            xs[-1] += units*z**e+3*z**40
            yield xs
    for n in (2,4,8):
        yield [1-Q(1,10**900)]*n


    # Repeated removals near the decision threshold. The last task
    # compensates all mass changes, so error accumulates in the remainder.
    for length in (1,3,7,12):
        for numerator in (-101,-100,-99,-1,0,1):
            xs = [Q(2,3)]*(3*length)+[Q(1,3)]*3
            z = Q(1,10**6*(2*len(xs)+1))
            err = Q(numerator,100)*z**46
            for j in range(length):
                xs[3*j] += err
            xs[-1] -= length*err
            yield xs
    for j in (2,3,5,8):
        for k in (1,2,4):
            xs = [Q(1)]*k+[Q(3,4)]*(4*j)+[Q(1,3)]*3
            z = Q(1,10**6*(2*len(xs)+1))
            for i in range(k):
                xs[i] -= z**40*(1-z)
            xs[-1] += k*z**40*(1-z)
            yield xs
    # Equalities and both sides at top-block, unit and half-band cuts.
    for s in (-1,0,1):
        for t in (-1,0,1):
            z = Q(1,10**6*9)
            top = 1-Q(1,16)+s*z**40
            gap = z**4 if s>0 else z**30
            gap *= 1+t*z
            yield [top,top-gap,Q(1,10),2-2*top+gap-Q(1,10)]
            yield [1-z**40*(1+s*z),Q(3,5),Q(1,4),Q(3,20)+z**40*(1+s*z)]
            top = half+z**16*(1+s*z)
            low = half-z**12*(1+t*z)
            yield [top,low,half,2-top-low-half]
    # Test strict guards at the low boundary without a compensating high task.
    for s in (-1,0,1):
        z = Q(1,10**6*9)
        top = half+z**16*(1+s*z)
        yield [top,Q(1,5),Q(1,5),Q(3,5)-top]
    for m in range(3,18):
        for h in range(m//2+1,m):
            if Q(h,m).denominator==m:
                xs = [Q(h,m)]*m+[half]*2
                z = Q(1,10**6*(2*len(xs)+1))
                xs[0] += z**31
                xs[1] -= z**31
                yield xs
                yield [Q(19,20)]*20+xs


    # Near-unit restoration alongside a long succession of high groups.
    for m in (3,5,8):
        for repeat in (1,4,9):
            for tail in ([],[Q(1,3)]*3,[Q(3,5),Q(2,5)]):
                xs = [Q(1)]*4+[Q(m-1,m)]*(m*repeat)+tail
                z = Q(1,10**6*(2*len(xs)+1))
                for j in range(4):
                    xs[j] -= z**41
                xs[-1] += 4*z**41
                yield xs
    # Several rational centers followed by an unequal, translated block.
    for e in (30,31,45,46,47,51,52,53,60):
        for s in (-1,1):
            xs = [Q(5,6)]*6+[Q(4,5)]*5+[Q(3,4)]*4+[Q(7,10)]*2+[Q(3,5)]
            z = Q(1,10**6*(2*len(xs)+1))
            xs[0] += s*z**e
            xs[15] += z**31
            xs[-1] -= s*z**e+z**31
            yield xs


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so assertions are enabled.')
    total = 0
    for xs in profiles():
        check(xs)
        total += 1
    for xs in ([Q(2,3)]*3+[half]*2, [Q(1,3)]*3, [Q(7,10)]*2+[Q(3,5)]):
        check(xs,C=1000000)
        total += 1
    assert stats['max consecutive removals']>=12
    assert all(stats['restored into '+m] for m in ('retire','high','low'))
    print(total,dict(stats))
