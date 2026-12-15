#!/usr/bin/env python3
"""Exact single-displacement initialization and a batch repair for b=2."""
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction
from random import Random

from check_hall_chains import dates, deficiency, verify
from check_interleaved import model, repair
from check_mixed_exchange import peel
from check_mixed_middle_row import common_intervals, interval_match, lift_large


def geometry(D, r, ds, info):
    (w, _, c), _, g = info[:3]
    A = [i for i, j in enumerate(w[:D], 1) if j >= D]
    Z = [v-D for v in c[g:]]
    b = len(ds)-r
    while b and ds[r+b-1] >= 3*D-2*r+2*b-1:
        b -= 1
    assert len(A) == r-g and A[0] > 2*g and Z[-1]-len(Z) <= b
    return g, A, Z, b


def match(D, r, ds, info, C, h, tail):
    """Full row test at one prescribed cut, second date and tail."""
    if 2*D+h+ds[0] < tail:
        return None
    H = 3*D+2*(len(ds)-2*r)
    req = common_intervals(D, *info[0][1:], C)
    for i, d in enumerate(ds[:r], 1):
        second = 2*D+h if i == 1 else H+i
        req.append((max(1, second-d-C), min(D, d-C), D-r+i-1))
    cols = interval_match(req, D)
    return sorted(cols, key=cols.get) if cols else None


def ready(D, r, ds, info, C, h, J):
    """Build a row that can release P directly, then verify that one move."""
    data, pairs, g, S, P, _ = info
    _, A, Z, b = geometry(D, r, ds, info)
    k, M = len(ds), D-r
    H = 3*D+2*(k-2*r)
    s = pairs[P][1]-D
    target = sorted([v for v in Z if v != h]+[s])
    stronger = [max(u, v) for u, v in zip(Z, target)]
    assert max(stronger)-len(Z) <= b
    c = data[2][:g]+[D+v for v in stronger]
    req = common_intervals(D, data[1], c, C)
    req.extend((max(1, l-C), min(D, u-C), M+i) for i, (l, u) in enumerate(J))
    cols = interval_match(req, D)
    assert cols
    w = lift_large(D, r, ds, data, cols, list(range(r)), C)
    assert g <= w[2*D+h-1] < M
    w[2*D+h-1], w[H+k] = M, -1
    z = dates(w, M+k)
    periods = (D,)*M+ds
    for d, t in zip(periods, z):
        assert all(0 < u-v <= d for v, u in zip([0]+t, t))
    anchors = [t[1] for t in z]
    assert deficiency(periods, anchors) == 1
    if pairs[P][0] <= C:
        j = next(i for i in range(g) if z[i][2] > D)
        z[P][0], z[S][0], z[j][2] = z[S][0], z[j][2], z[P][0]
    elif pairs[P][0] <= D:
        z[P][0], z[S][0] = z[S][0], z[P][0]
    z[P][1:] = [z[P][2], H+k+1]
    for j, v in enumerate(target, g):
        z[j] = z[j][:2]+[2*D+v]
    anchors[P] = z[P][1]
    assert anchors == [t[1] for t in z] and deficiency(periods, anchors) == 0
    verify(D, r, ds, z)
    return sorted(cols, key=cols.get)


def initialize(D, r, ds, info, stats):
    """Given a strict model, return (cut, stolen offset, row) or None."""
    g, A, Z, b = geometry(D, r, ds, info)
    p = len(A)
    m = len(ds)-2*r
    H = 3*D+2*m
    h = next((v for v in Z if 2*D+v+ds[0] >= H+1), None)
    if h is None or 2*D+h > 2*ds[0]:
        stats['first impossible'] += 1
        return None
    J = [(2*D+h-ds[0], ds[0])]
    J.extend((H+i-d, d) for i, d in enumerate(ds[1:r], 2))
    if any(l > u for l, u in J):
        stats['other empty'] += 1
        return None
    sigma = max(bisect_right(ds, D+v, 0, r)-min(v, g)-bisect_right(A, v)
                for v in range(D+1))
    assert 0 <= sigma <= p
    C = A[-sigma]-1 if sigma else D
    assert C >= g*D//r
    row = match(D, r, ds, info, C, h, H+1)
    if b+2*p <= r:
        S = [t for t in A if t > C]+list(range(D+1, D+C+1))
        small = [(bisect_left(S, l)+1, bisect_right(S, u), i)
                 for i, (l, u) in enumerate(J)]
        assert (interval_match(small, len(S)) is not None) == (row is not None)
        stats['middle only'] += 1
        if row:
            row = ready(D, r, ds, info, C, h, J)
            stats['one move constructed'] += 1
            if info[4] != info[5]:
                stats['bypassed bridge'] += 1
        if ds[-1] <= H+len(ds)+r-3:
            K = (D+2*m+r+1)//2
            assert m <= g and C >= K
            if ds[1] >= D+K:
                U = [max(1, h-(ds[0]-D))]+list(range(K-r+2, K+1))
                assert len(set(U)) == r
                assert all(l <= D+v <= u and D+v in S for v, (l, u) in zip(U, J))
                assert row
                stats['scalar accepted'] += 1
    stats[('shift' if sigma else 'end')+(' success' if row else ' failure')] += 1
    return (C, h, row) if row else None


def crosscheck(D, r, ds, info, stats, exhaustive=False):
    g, A, Z, b = geometry(D, r, ds, info)
    H = 3*D+2*(len(ds)-2*r)
    result = initialize(D, r, ds, info, stats)
    if ds[-1] <= H+len(ds)+r-3:
        assert len(ds)-2*r <= g
    if b == 2 and r >= 4 and ds[-1] <= H+len(ds)+r-3:
        assert ds[r:r+2] == (2*D+1,)*2
        assert A == [D-((D-1)//r)]
        assert Z[:3*g] == list(range(2, 3*g+2))
        if 2*ds[1] >= H+r:
            assert bool(result) == (3*ds[0] >= H+1)
            stats['b=2 scalar checked'] += 1
    # No prefix pruning. Scan all cuts, using dominance only for larger runs.
    tails = (H+1, H+len(ds)+1) if exhaustive else (H+1,)
    valid = set()
    for tail in tails:
        candidates = [h for h in Z if 2*D+h+ds[0] >= tail]
        for h in candidates if exhaustive else candidates[:1]:
            for C in range(D+1):
                stats['reference tests'] += 1
                if match(D, r, ds, info, C, h, tail):
                    valid.add(C)
    assert bool(result) == bool(valid), (D, r, ds, result, valid)
    if result:
        C, h, row = result
        assert C == max(valid)
        moves = repair(D, r, ds, info, C, row, h, True, Counter())
        stats['repaired in '+str(len(moves))] += 1
    stats['profiles'] += 1


def batch(D, r, ds, info, n):
    """Construct all partial words and replay the n releases."""
    g, A, Z, b = geometry(D, r, ds, info)
    k, M, L = len(ds), D-r, D-2*r
    m, s = k-2*r, ds[0]-D
    H = 3*D+2*m
    B = max(1, 2*m-s)
    a = max(0, B-s)
    assert b == 2 and g == r-1 and m <= g and 1 <= n <= r-3
    assert all(d >= D+a+i for i, d in enumerate(ds[:n], 1))
    assert all(d >= max(2*D-r+i, D+r+2*m) for i, d in enumerate(ds[n:r], n+1))
    mid = list(range(a+1, a+n+1))+list(range(D-r+n+1, D+1))
    left = sorted(set(range(1, D+1))-set(mid))
    y, x = left[:g], left[g:]
    cols = dict(enumerate(y+x+mid))
    w = lift_large(D, r, ds, info[0], cols, list(range(r)), D)
    z = dates(w, M+k)
    stolen = list(range(B+1, B+n+1))
    assert set(stolen) <= set(Z)
    assert all(u <= v <= f for u, v, f in zip(Z, x, info[0][1][g:]))
    thirds = sorted(set(Z)-set(stolen))
    for i in range(1, n+1):
        z[M+i-1] = [D+a+i, 2*D+B+i, H+i]
    periods = (D,)*M+ds
    for step in range(n+1):
        if step:
            assert z[D+step][1] == 2*D+L+2*step+2
            thirds.append(L+2*step+2)
            z[D+step][1:] = [H+r+step+1, H+k+step]
        for j, v in enumerate(x):
            z[g+j] = [info[0][1][g+j], D+v]
            if j < len(thirds):
                z[g+j].append(2*D+thirds[j])
        taken = [v for t in z for v in t]
        assert len(set(taken)) == len(taken) == 3*(M+k)-n+step
        for d, t in zip(periods, z):
            assert all(0 < u-v <= d for v, u in zip([0]+t, t))
        assert deficiency(periods, [t[1] for t in z]) == n-step
    verify(D, r, ds, z)


def sweep():
    stats = Counter()
    for r in range(5, 10):
        D = 7*r
        H = 3*D+2
        for b in range(2, r):
            for s in (1, D//2, D-1):
                ds = (D+s,)+(2*D,)*(r-1)+(2*D+1,)*b+(H,)*(r+1-b)
                if sum(Fraction(D, d) for d in ds) <= r:
                    info = model(D, r, ds)
                    if info:
                        crosscheck(D, r, ds, info, stats, True)
    print('All cuts, both tails, all tail-compatible offsets', dict(stats))


def samples():
    rng = Random(98351)
    stats = Counter()
    for i in range(1800):
        r = rng.randint(6, 19)
        D = rng.randint(7*r, 9*r)
        m = rng.randint(1, 4)
        H = 3*D+2*m
        b = 2 if i%5 == 0 else rng.randint(2, r-1)
        u = rng.randint(1, b-1)
        outer = [2*D+u]*b
        if i%3 == 0:
            outer = sorted(2*D+rng.randint(0, b-1) for _ in range(b))
        middle = sorted(rng.randint(2*D-r, 2*D) for _ in range(r))
        middle[0] = D+rng.randint(1, 2*m+3)
        if i%4 == 0:
            for j in range(1, rng.randint(2, r)):
                middle[j] = (H+j+2)//2+rng.randint(-2, 3)
        if i%4 == 1:
            middle[1:] = [2*D]*(r-1)
        ds = tuple(sorted(middle)+outer+[H if i%2 else 20*D]*(r+m-b))
        if sum(Fraction(D, d) for d in ds) > r:
            continue
        info = model(D, r, ds)
        if info:
            crosscheck(D, r, ds, info, stats)
    print('Seeded all-cut checks', dict(stats))


def boundary():
    stats = Counter()
    r, D = 30, 210
    H = 3*D+2
    v = H//2
    ds = (v+1, v+1, v+2, v+2)+(2*D+1,)*(r-2)+(H,)*(r-1)
    assert peel(D, r, ds)[0] == ds
    crosscheck(D, r, ds, model(D, r, ds), stats)
    assert stats['end failure'] == 1
    for r in range(12, 37):
        D, H = 7*r, 21*r+2
        ds = (D+2,)+(2*D,)*r+(2*D+1,)*2+(H,)*(r-2)
        info = model(D, r, ds)
        if info:
            crosscheck(D, r, ds, info, stats)
    for r in range(18, 37):
        D, H = 7*r, 21*r+2
        ds = (D+5,)+(2*D,)*r+(2*D+8,)*9+(H,)*(r-9)
        info = model(D, r, ds)
        assert info[4] != info[5]
        crosscheck(D, r, ds, info, stats)
    assert stats['bypassed bridge'] >= 19
    print('Interior collision and tied outer cases', dict(stats))


def families():
    for n in range(1, 41):
        r = 6*n+6
        D = 7*r
        H = 3*D+2
        ds = (D+n,)*n+(2*D+1,)*(r-n+2)+(H,)*(r-1)
        assert peel(D, r, ds)[0] == ds and 2*ds[n-1] < H+1
        info = model(D, r, ds)
        assert bool(initialize(D, r, ds, info, Counter())) == (n == 1)
        batch(D, r, ds, info, n)
    print('Peeled family, exact deficiencies down to zero: n=1..40')
    total = 0
    for r in range(6, 25):
        D = 7*r+1
        for m in range(1, r):
            for n in range(1, r-2):
                s = max(n, (2*m+n+2)//3)
                ds = (D+s,)*n+(2*D+1,)*(r-n+2)+(3*D+2*m,)*(r+m-2)
                if sum(Fraction(D, d) for d in ds) > r:
                    continue
                batch(D, r, ds, model(D, r, ds), n)
                total += 1
    print('Additional batch replays', total)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    boundary()
    families()
    samples()
    sweep()
