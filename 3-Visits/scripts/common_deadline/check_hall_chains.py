#!/usr/bin/env python3
"""Replay Hall repairs on compressed mixed calendars. Run without -O."""
import argparse
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from heapq import heappop, heappush
from itertools import permutations

from check_mixed_middle_row import (base, boundaries, common_intervals,
    exhaustive, interval_match, lift_large, middle_intervals,
    random_profiles, replay, tight_profiles)
from check_mixed_exchange import attempt, peel


def dates(word, n):
    out = [[] for _ in range(n)]
    for day, j in enumerate(word, 1):
        if j != -1:
            out[j].append(day)
    return out


def verify(D, r, ds, triples):
    w = [-1]*(3*len(triples))
    for i, triple in enumerate(triples):
        for t in triple:
            assert 1 <= t <= len(w) and w[t-1] == -1
            w[t-1] = i
    replay(D, r, ds, w)


def windows(periods, anchors):
    T = 3*len(periods)
    assert len(set(anchors)) == len(periods) == len(anchors)
    for d, m in zip(periods, anchors):
        assert 2 <= m <= min(2*d, T-1)
        yield max(1, m-d), min(d, m-1)
        yield m, m
        yield m+1, min(m+d, T)


def deficiency(periods, anchors):
    jobs = sorted(windows(periods, anchors), reverse=True)
    pending = []
    missed = 0
    for day in range(1, 3*len(periods)+1):
        while jobs and jobs[-1][0] <= day:
            heappush(pending, jobs.pop()[1])
        while pending and pending[0] < day:
            heappop(pending)
        if pending:
            heappop(pending)
        else:
            missed += 1
    return missed


def repair(D, r, ds, row, h, keep, data):
    """One stolen late third. Return number of relocations in the proof."""
    M, L, k = D-r, D-2*r, len(ds)
    H = 3*D+2*(k-2*r)
    assert D >= 7*r and r >= 2 and 2*r < k < 9*r/2
    assert 1 <= h <= L and keep in (H+1, H+k+1)
    assert sorted(row) == list(range(D))
    word = lift_large(D, r, ds, data, {i:x for x,i in enumerate(row,1)},
                      list(range(r)), D)
    assert word[2*D+h-1] in range(r, M)
    hole = 2*H+k+2-keep
    word[hole-1] = -1
    word[2*D+h-1] = M
    p = dates(word, M+k)
    periods = (D,)*M+ds
    assert p[D] == [2*D+L+1, 2*D+L+2, H+r+1]
    for d, ts in zip(periods, p):
        assert all(0 < t-s <= d for s,t in zip([0]+ts, ts))
    x = sorted(t[1]-D for t in p[r:M])
    u = p[M][0]-D
    assert all(j <= v <= 2*r+j for j,v in enumerate(x,1))
    a = [ts[1] for ts in p]
    assert deficiency(periods, a) == 1
    tight = any(v == j for j,v in enumerate(x,1) if j >= h)
    if tight:
        assert x[h-1] == h < u
        old = a.index(D+h)
        a[old] = D+u
        p[M][0] = D+h
        x[h-1] = u
        x.sort()
        assert deficiency(periods, a) == 1
    for j,v in enumerate(x,1):
        z = j if j < h else j+1 if j < L else L+2
        p[r+j-1] = [2*r+j, D+v, 2*D+z]
    p[D] = sorted([p[D][0], hole, H+r+1])
    a[D] = p[D][1]
    assert sorted(a) == sorted(t[1] for t in p)
    assert deficiency(periods, a) == 0
    verify(D, r, ds, p)
    return 1+int(tight)


def sharp(D, check_all=False):
    r, M, H = 3, D-3, 3*D+2
    ds = (3*D//2+1, 2*D+1, 2*D+1)+(H,)*4
    assert peel(D, r, ds)[0] == ds
    row = [3,0,1,2,M,M+1,M+2]+list(range(4,M))
    data = base(D, r, ds)
    assert repair(D,r,ds,row,1,H+1,data) == 2
    word = lift_large(D,r,ds,data,{i:x for x,i in enumerate(row,1)},[0,1,2],D)
    word[H+7] = -1
    word[2*D] = M
    a = [x[1] for x in dates(word,D+4)]
    periods = (D,)*M+ds
    for b in (2*D+1, H):
        assert sum(y <= b for _,y in windows(periods,a)) == b+1
    count = 0
    if check_all:
        for i,d in enumerate(periods):
            for m in range(2, min(2*d, len(word)-1)+1):
                if m not in a:
                    assert deficiency(periods, a[:i]+[m]+a[i+1:]) >= 1
                    count += 1
    return count


def small_permutations():
    # All assignments to the first seven columns, fixed suffix.
    D, r, M, H = 21, 3, 18, 65
    ds = (32,43,43,65,65,65,65)
    data = base(D,r,ds)
    stats = Counter()
    for block in permutations([0,1,2,3,M,M+1,M+2]):
        row = list(block)+list(range(4,M))
        pos = [row.index(i)+1 for i in range(D)]
        if any(pos[i] > 4+i for i in range(3)):
            continue
        if pos[M+1] < 3 or pos[M+2] < 4:
            continue
        for h in range(1,5):
            if pos[3] >= 1 and 2*D+h-(D+pos[M]) <= ds[0]:
                stats[repair(D,r,ds,row,h,H+1,data)] += 1
    return stats


def scaled(u):
    D, r, H = 37*u, 4*u, 113*u
    ds = tuple(d*u for d in (52,73,73,73,74,110,116,120,122) for _ in range(u))
    data = base(D,r,ds)
    assert max(data[2]) == 67*u
    assert sum(min(3,104*u//d) for d in ds) == 6*u
    row = list(range(15*u))+list(range(33*u,37*u))+list(range(15*u,33*u))
    w = lift_large(D,r,ds,data,{j:i for i,j in enumerate(row,1)},list(range(r)),36*u)
    for i in range(1,u+1):
        x,y,z = 103*u+i,105*u+2*i,H+i
        assert (w[x-1],w[y-1],w[z-1]) == (32*u+i-1,38*u+i-1,33*u+i-1)
        w[x-1],w[y-1],w[z-1] = w[z-1],w[x-1],w[y-1]
    replay(D,r,ds,w)
    if u <= 10:
        a = [t[1] for t in dates(w,42*u)]
        for i in range(1,u+1):
            a[38*u+i-1] = 105*u+2*i
            assert deficiency((D,)*(33*u)+ds, a) == i


def batch(D,r,ds,p):
    """The rank sufficient condition for p prescribed thefts."""
    k = len(ds)
    m, L, H = k-2*r, D-2*r, 3*D+2*(k-2*r)
    assert D >= 7*r and 0 < m and 2*k < 9*r and 1 <= p <= r
    s = max(p,(2*m+p+2)//3)
    if ds[0] < D+s or any(d < max(2*D-r+i,D+r+2*m)
                           for i,d in enumerate(ds[p:r],p+1)):
        return False
    if any(d < 3*D-2*r+2*i-1 for i,d in enumerate(ds[r:],1)):
        return False
    a, b = s-p, 2*s-p
    early = sorted(set(range(1,r+p+1))-set(range(a+1,a+p+1)))[:r]
    late = sorted(set(range(1,D-r+p+1))-set(early)-set(range(a+1,a+p+1)))
    assert len(late) == L and b+p <= L
    z = [j for j in range(1,L+1) if not b < j <= b+p]+[L+2*i for i in range(1,p+1)]
    triples = [(i,r+i,D+x) for i,x in enumerate(early,1)]
    triples += [(2*r+j,D+x,2*D+y) for j,(x,y) in enumerate(zip(late,z),1)]
    triples += [(D+a+i,2*D+b+i,H+i) for i in range(1,p+1)]
    triples += [(2*D-r+i,H+i,H+k+i) for i in range(p+1,r+1)]
    for i in range(1,k-r+1):
        t = 2*D+L+2*i-1
        triples.append((t,H+r+i,H+k+i) if i<=p else (t,t+1,H+r+i))
    verify(D,r,ds,triples)
    return True


def batch_checks():
    n = 0
    for r in range(1,13):
        for D in (7*r, 8*r+3):
            for m in range(1,(5*r-1)//2+1):
                for p in range(1,r+1):
                    s = max(p,(2*m+p+2)//3)
                    ds = (D+s,)*p+tuple(max(2*D-r+i,D+r+2*m) for i in range(p+1,r+1))
                    ds += tuple(3*D-2*r+2*i-1 for i in range(1,r+m+1))
                    assert batch(D,r,ds,p)
                    n += 1
    return n


def rerank(D,r,ds):
    """Try one donor, rematch common second dates by rank, then insert."""
    M, k = D-r, len(ds)
    H = 3*D+2*(k-2*r)
    w,a,b = base(D,r,ds)
    for C in range(D,-1,-1):
        for o in range(r,k):
            A,B = [i for i,v in enumerate(w,1) if v == M+o]
            if B <= D:
                continue
            for hole,keep in ((H+1,H+k+1),(H+k+1,H+1)):
                donor = [A+D*(A>C)]+sorted([H+o+1,hole])
                if max(t-s for s,t in zip([0]+donor,donor)) > ds[o]:
                    continue
                for idx,z in enumerate(b):
                    if not (z>D and keep-ds[0] <= z+D <= 2*ds[0]):
                        continue
                    nb = sorted(b[:idx]+[B]+b[idx+1:])
                    if any(not 1 <= y-x <= D for x,y in zip(a,nb)):
                        continue
                    fixed = common_intervals(D,a,nb,C)
                    req = [(max(1,z+D-ds[0]-C),min(D,ds[0]-C),M)]
                    req += middle_intervals(D,r,ds,H-3*D,list(range(r)),C)[1:]
                    cols = interval_match(fixed+req,D)
                    if cols is None:
                        continue
                    out = lift_large(D,r,ds,(w,a,b),cols,list(range(r)),C)
                    for j,t in enumerate(nb):
                        out[t-1+D*(t>C)] = j
                    out[z+D-1] = M
                    out[hole-1] = M+o
                    replay(D,r,ds,out)
                    return C,ds[o],z+D,B+D,hole


def backward(D,r,ds):
    free = [a*D+i for a in range(3) for i in range(1,r+1)]
    free += list(range(3*D+1,3*(D-r+len(ds))+1))
    triples = []
    for d in reversed(ds):
        z = free.pop()
        j = bisect_right(free,2*d)-1
        if j < 0 or z-free[j]>d:
            return False
        y = free.pop(j)
        j = bisect_right(free,min(d,y-1))-1
        if j < 0 or y-free[j]>d:
            return False
        triples.append((free.pop(j),y,z))
    verify(D,r,ds,[(j,D+j,2*D+j) for j in range(r+1,D+1)]+triples[::-1])
    return True


def sample():
    bad = []
    for D,r,ds in random_profiles(8000,8128,False):
        if r > 12:
            continue
        stats = Counter()
        attempt(D,r,ds,stats,{},2000,True)
        assert not stats['limited']
        if stats['exhausted']:
            core,rest = peel(D,r,ds)
            assert not rest and backward(D,r,core)
            result = rerank(D,r,core) if len(core)>2*r else None
            assert result or len(core)<=2*r
            bad.append((D,r,core,result))
    assert len(bad) == 9
    for case in bad:
        print('backward OK, rerank if large:',case)


def broad():
    modes = [('small boxes',((D,r,ds) for D,r in [(7,1),(8,1),(14,2),(15,2)]
                              for ds in exhaustive(D,r))),
             ('boundary',boundaries(12)), ('wide',random_profiles(8000,8128,False)),
             ('tight',tight_profiles(5000,8130))]
    for name,gen in modes:
        counts = Counter()
        for D,r,ds in gen:
            if r>12:
                continue
            core,_ = peel(D,r,ds)
            if len(core)<=r:
                counts['rounds'] += 1
            else:
                counts['backward' if backward(D,r,core) else 'miss'] += 1
        print(name,dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('run without -O')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--broad',action='store_true')
    args = parser.parse_args()
    print('D=21 legal single relocations excluded:',sharp(21,True))
    for D in range(22,121):
        sharp(D)
    print('sharp examples D=21..120: OK')
    print('D=21 permutation slice, moves used:',dict(small_permutations()))
    print('batch rank boundary cases:',batch_checks())
    for u in range(1,101):
        scaled(u)
    print('scaled u=1..100: OK')
    sample()
    if args.broad:
        broad()
