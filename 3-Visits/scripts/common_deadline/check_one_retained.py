#!/usr/bin/env python3
"""Single displaced third in calendars with one retained outer pair."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from random import Random

from check_hall_chains import dates, deficiency, verify, windows
from check_mixed_exchange import peel
from check_mixed_middle_row import (base, common_intervals, interval_match,
                                    lift_large, middle_intervals)


def model(D, r, ds):
    k, M, L = len(ds), D-r, D-2*r
    t = ds[r]-2*D
    assert D >= 7*r and r >= 2 and 2*r < k and 2*k < 9*r
    assert tuple(sorted(ds)) == ds and ds[0] > D
    assert sum(Q(D, d) for d in ds) <= r
    assert 0 <= t <= L
    assert all(d >= 3*D-2*r+2*i-1 for i,d in enumerate(ds[r+1:],2))
    g = r-int(t == 0)
    Z = [i for i in range(1,L+2) if i != t]
    data = base(D,r,ds)
    w,a,b = data
    assert a == list(range(1,g+1))+list(range(2*g+1,2*g+len(Z)+1))
    assert b == list(range(g+1,2*g+1))+[D+i for i in Z]
    assert [i for i,x in enumerate(w,1) if x == D] == [D+t, D+L+2]
    assert w[2*M+2:] == [i for i in range(D+1,M+k) for _ in range(2)]
    return data, g, Z


def start(D,r,ds,info,C,row,h,early=True):
    data,g,Z = info
    k,M = len(ds),D-r
    H = 3*D+2*(k-2*r)
    assert sorted(row) == list(range(D)) and h in Z
    w = lift_large(D,r,ds,data,{i:x for x,i in enumerate(row,1)},list(range(r)),C)
    hole = H+k+1 if early else H+1
    assert w[hole-1] == M and w[2*D+h-1] == g+Z.index(h)
    w[hole-1] = -1
    w[2*D+h-1] = M
    p = dates(w, M+k)
    for d,ts in zip((D,)*M+ds,p):
        assert all(0 < y-x <= d for x,y in zip([0]+ts,ts))
    return p,hole


def repair(D,r,ds,info,C,row,h,early=True):
    p,hole = start(D,r,ds,info,C,row,h,early)
    _,g,Z = info
    M,L,t = D-r,D-2*r,ds[r]-2*D
    periods = (D,)*M+ds
    anchors = [v[1] for v in p]
    assert deficiency(periods,anchors) == 1
    history = []

    def step(old,new,final=False):
        assert new not in anchors
        anchors[anchors.index(old)] = new
        assert deficiency(periods,anchors) == int(not final)
        history.append((old,new))

    x = sorted(v[1]-D for v in p[g:M])
    first = list(range(2*g+1,2*g+len(Z)+1))
    assert all(z <= v <= f for z,v,f in zip(Z,x,first))
    target = L+2
    donor = D
    if C < 2*g:
        assert x == first
        first = [v[0] for v in p[g:M]]
    else:
        # Normalize the first visits without changing an anchor.
        if t == 0 and C < D:
            spare = [i for i in list(range(g))+list(range(M,D))
                     if p[i][2 if i < g else 0] <= D]
            assert len(spare) == 1
            i = spare[0]
            p[i][2 if i < g else 0] = D
        y = [v[2]-D for v in p[:g]]
        u = [v[0]-D for v in p[M:D]]
        assert sorted(y+u+x) == list(range(int(t > 0 or C == D),
                                           D+int(t > 0 or C == D)))

        def exchange(v,i,idx):
            assert v in x and p[i][idx] > D+v
            step(D+v,p[i][idx])
            x[x.index(v)] = p[i][idx]-D
            x.sort()
            p[i][idx] = D+v

        if t > 0:
            lo,hi = sorted([t,h])
            gaps = sorted(y+u)
            v = lo if gaps[0] > lo else hi if gaps[1] > hi else None
            if v is not None:
                exchange(v,y.index(max(y)),2)
        else:
            # If X occupies column D, its deadline is 2D.
            if C == D and u[0] == D:
                p[M][0],p[M+1][0] = p[M+1][0],p[M][0]
            if C == D:
                donor = D+1
                target = L+4
            if r >= 3 and x[-1] < target:
                assert C == D and r == 3
                v = h if x[h-1] == h else x[-1]
                exchange(v,M,0)
            elif C < D and x[-1] < target:
                assert r == 2 and x[-1] == L+1
                exchange(h,M,0)
            elif x[h-1] == h:
                if max(y) > h:
                    exchange(h,y.index(max(y)),2)
                else:
                    assert C < D and min(u) > h
                    exchange(h,M,0)
            if C == D and r == 2:
                exchange(x[-1],M+1,0)
                first[-1] = D
                p[D][0] = D-1
    z = [j for j in Z if j != h]+[target]
    for i,(f,v,j) in enumerate(zip(first,x,z),g):
        p[i] = [f,D+v,2*D+j]
    old = p[donor][1]
    assert old == 2*D+target
    p[donor] = sorted([p[donor][0],p[donor][2],hole])
    step(old,p[donor][1],True)
    assert sorted(anchors) == sorted(ts[1] for ts in p)
    verify(D,r,ds,p)
    assert len(history) <= 2+int(r==2 and t==0 and C==D)
    return history


def sharp2(D):
    r,M,H = 4,D-4,3*D+2
    ds = (3*D//2+1,)+(2*D+1,)*4+(H,)*4
    info = model(D,r,ds)
    assert peel(D,r,ds)[0] == ds
    row = [0,4,1,2,3]+list(range(M,M+4))+list(range(5,M))
    path = repair(D,r,ds,info,D,row,2)
    assert path == [(D+2,D+5),(3*D-6,H+5)]
    return ds, info, row


def sharp3(D):
    r,M,H = 2,D-2,3*D+4
    ds = (3*D//2+1,2*D,2*D,3*D-1,32*D*D,32*D*D)
    info = model(D,r,ds)
    assert len(peel(D,r,ds)[0]) < len(ds)
    row = [1,0,M]+list(range(2,M))+[M+1]
    path = repair(D,r,ds,info,D,row,1)
    assert path == [(D+1,D+2),(2*D-1,2*D),(3*D,H+4)]
    return ds, info, row


def lower(D,r,case,h,radius):
    ds,info,row = case
    p,_ = start(D,r,ds,info,D,row,h)
    periods = (D,)*(D-r)+ds
    a = [v[1] for v in p]
    ranges = [(1,2*D+2),(1,3*D+2)] if radius == 1 else [
        (1,2*D+1),(1,3*D-1),(1,3*D+3),(D+4,2*D)]
    # Check a Hall witness as well as the independent EDF score.
    def check(b):
        jobs = list(windows(periods,b))
        assert any(sum(l<=x and y<=v for x,y in jobs)>v-l+1 for l,v in ranges)
        assert deficiency(periods,b)>0

    check(a)
    def change(b,labels):
        if not labels:
            check(b)
            return 1
        i = labels[0]
        total = 0
        for m in range(2,min(2*periods[i],3*len(b)-1)+1):
            if m != a[i] and m not in b:
                b[i] = m
                total += change(b,labels[1:])
                b[i] = None
        return total
    for size in range(1,radius+1):
        total = 0
        for labels in combinations(range(len(a)),size):
            b = list(a)
            for i in labels:
                b[i] = None
            total += change(b,labels)
        print('D',D,'changed labels',size,'excluded',total)


def sweep():
    rng = Random(20261215)
    counts = Counter()
    cuts = Counter()
    for r in range(2,7):
        D = 7*r
        for t in range(D-2*r+1):
            # Large discarded deadlines allow all retained positions.
            k = 2*r+1
            ds = (2*D,)*r+(2*D+t,)+(100*D,)*r
            info = model(D,r,ds)
            (w,a,b),g,Z = info
            for C in range(D+1):
                for early in (True,False):
                    h = Z[0] if early else Z[-1]
                    keep = 3*D+2+1+(0 if early else k)
                    intervals = common_intervals(D,a,b,C)+[
                        (max(1,h-C),min(D,2*D-C),D-r)]
                    intervals += middle_intervals(D,r,ds,2,list(range(r)),C)[1:]
                    cols = interval_match(intervals,D)
                    if not cols or keep-(2*D+h)>ds[0]:
                        continue
                    row = sorted(cols,key=cols.get)
                    bounds = {j:(lo,hi) for lo,hi,j in intervals}
                    for _ in range(3*D):
                        i,j = rng.sample(range(D),2)
                        lo,hi = bounds[row[i]]
                        ll,hh = bounds[row[j]]
                        if lo<=j+1<=hi and ll<=i+1<=hh:
                            row[i],row[j] = row[j],row[i]
                    path = repair(D,r,ds,info,C,row,h,early)
                    cuts['early' if C<2*g else 'last' if C==D else 'interior'] += 1
                    counts[(int(t>0),len(path))] += 1
    print('cut sweep:',sum(counts.values()),dict(cuts),dict(counts))


def targeted():
    # Explicit boundary cases: t=0 and all middle columns at the far right.
    cases = Counter()
    for r in range(2,7):
        for D in (7*r,9*r+1):
            M = D-r
            for m in (1,(5*r-1)//2):
                ds = (2*D,)*(r+1)+(100*D,)*(r+m-1)
                info = model(D,r,ds)
                _,g,Z = info
                for C in [D-1,D]:
                    for z in (0,1):
                        # y columns first or last among the low columns.
                        low = list(range(g))
                        late = list(range(g,M))
                        if not z:
                            order = low+late
                        elif C == D-1:
                            order = [0]+late[:g]+low[1:]+late[g:]
                        else:
                            order = late[:g]+low+late[g:]
                        row = order+list(range(M,D))
                        for h in [Z[0],Z[-1]]:
                            for first in (True,False):
                                if not first and 3*m+2*r+1-h>D:
                                    continue
                                path = repair(D,r,ds,info,C,row,h,first)
                                cases[len(path)] += 1
    print('rightmost middle columns:',sum(cases.values()),dict(cases))


def several():
    """Check the prefix argument for the separated reservation block."""
    counts = Counter()
    for r in range(3,10):
        D = 7*r
        M,L,H = D-r,D-2*r,3*D+2
        for b in range(2,r):
            for start_at in (2, r, L):
                ds = (2*D,)*r+tuple(2*D+start_at+i for i in range(b))+(100*D,)*(r+1-b)
                assert sum(Q(D,d) for d in ds)<=r
                data = base(D,r,ds)
                w,a,seconds = data
                assert a == list(range(1,r+1))+list(range(2*r+1,D+1))
                assert seconds[:r] == list(range(r+1,2*r+1))
                Z = [v-D for v in seconds[r:]]
                loc = dates(w,M+len(ds))
                assert all(D<loc[i][0] for i in range(D,D+b))
                donor = min(range(D,D+b),key=lambda i:loc[i][1])
                s = loc[donor][1]-D
                for h in {Z[0],Z[len(Z)//2],Z[-1]}:
                    for front in [True, False]:
                        # Make the first late anchor tight, or use EDF.
                        req = common_intervals(D,a,seconds,D)
                        req += [(max(1,2+i),D,M+i-1) for i in range(2,r+1)]
                        req.append((1,D,M))
                        cols = interval_match(req,D)
                        if front:
                            xcols = [1]+list(range(2*r+2,D+1))
                            assert all(v>=z for v,z in zip(xcols,Z))
                            cols = dict(enumerate(list(range(2,r+2))+xcols+list(range(r+2,2*r+2))))
                        assert cols and all(lo<=cols[i]<=hi for lo,hi,i in req)
                        full = lift_large(D,r,ds,data,cols,list(range(r)),D)
                        full[2*D+h-1] = M
                        full[H+len(ds)] = -1
                        p = dates(full,M+len(ds))
                        x = sorted(v[1]-D for v in p[r:M])
                        j = max(range(r),key=lambda i:p[i][2])
                        v = p[j][2]-D
                        candidates = [t for t in x if h<=t<v]
                        if candidates:
                            lo = min(candidates)
                            p[j][2] = D+lo
                            x[x.index(lo)] = v
                            x.sort()
                        z = sorted([i for i in Z if i!=h]+[s])
                        for i,(u,t) in enumerate(zip(x,z),1):
                            p[r+i-1] = [2*r+i,D+u,2*D+t]
                        p[donor] = [p[donor][0],p[donor][2],H+len(ds)+1]
                        verify(D,r,ds,p)
                        counts[1+bool(candidates)] += 1
    print('separated outer blocks:',sum(counts.values()),dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    for D in range(28,128):
        sharp2(D)
    for D in range(14,114):
        sharp3(D)
    print('sharp families: 100 reduced pairs of moves, 100 unreduced triples')
    lower(28,4,sharp2(28),2,1)
    lower(14,2,sharp3(14),1,2)
    targeted()
    sweep()
    several()
