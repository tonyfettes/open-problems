#!/usr/bin/env python3
"""Direct calendar and monotone anchor chain for two retained pairs."""
from collections import Counter
from fractions import Fraction as F
from random import Random

from check_hall_chains import deficiency, verify, windows
from check_mixed_exchange import peel
from check_single_displacement_init import initialize
from check_interleaved import model


def parameters(D, r, ds):
    n = len(ds)-r
    assert r >= 2 and D >= 7*r and r < n and 2*n < 7*r
    assert ds == tuple(sorted(ds)) and ds[0] > D
    s = [d-D for d in ds[:r]]
    E = ds[r:]
    assert E[0] >= 2*D and E[1] <= 3*D-2*r+2
    assert all(e >= 3*D-2*r+2*j-1 for j, e in enumerate(E[2:], 3))
    W = sum(F(3*x, D+x) for x in s)
    cost = sum(F(3*D, e) for e in E)
    assert W >= cost
    t, v = max((j-max(0, e-3*D), max(0, e-3*D)) for j, e in enumerate(E, 1))
    q = max(j-t for j, e in enumerate(E, 1) if e <= 3*D+3*r+j-t)
    c = 2 if E[1] == 2*D else int(E[0] <= 2*D+r)
    bonus = [0, F(2, 5), 1][c]
    assert 2 <= t <= r and 0 <= v <= q <= n-t
    assert cost >= t+F(3*D*q, 3*D+3*r+q)+bonus
    L = sum(x >= D for x in s)
    # Rank constraints for a suffix use its minimum slack minus index.
    rank_min = D+1
    d = r
    for i in range(r-1, -1, -1):
        rank_min = min(rank_min, s[i]-i)
        if rank_min+i >= 1 and s[i] >= max(q, q+t-r+i-L):
            d = i
    A = r-d
    h = max(0, t-A)
    z = max(0, h-L)
    Q = q+z
    K = (D+Q+1)//2
    assert Q == max(q, q+t-A-L) and Q <= 3*r
    if d:
        u = next(i for i, x in enumerate(s[d-1:]) if x < max(i+1, q, q+t-A-1-L))
        assert s[d+u-1] <= max(u, Q-1)
        assert sum(F(3*x, D+x) for x in s[:d+u]) <= F(3*d*max(Q-1, 0), 7*r)+u
    assert L <= A and h <= A and A >= 2
    assert all(x >= max(Q, i) for i, x in enumerate(s[d:], 1))
    assert all(x >= K for x in s[r-h:])
    a = A
    while a > max(t, 2+c) and s[r-a] < a-t:
        a -= 1
    if c == 1 and a == 2:
        assert (r, t, q) == (2, 2, 0)
    if c == 2 and a < 4:
        assert a == 3 and t in (2, 3)
        if t == 3:
            assert r == 3 and q == 0 and 2*s[-1] >= D+1
            h, z, K = 1, 1, (D+2)//2
    return t, v, q, c, a, h, z, K


def construct(D, r, ds, chain=True, observe=None):
    """Return a schedule. With chain=True also check the initial state and releases.

    An optional observe callback receives (remaining deficiency, immutable visits)
    at initialization and after each move. Disable chain for the direct construction.
    """
    if r == 1:
        assert D >= 7 and ds == (3*D,)*3
        triples = [[i, D+i, 2*D+i] for i in range(1, D)]
        triples += [[D*i, 3*D+i, 3*D+3+i] for i in range(1, 4)]
        verify(D, r, ds, triples)
        if chain:
            replay_chain((D,)*(D-1)+ds, triples, D-1, range(D-1, D), 3*D, observe)
        return triples
    t, v, q, c, a, h, z, K = parameters(D, r, ds)
    M, n, d = D-r, len(ds)-r, r-a
    tiny = c == 1 and a == 2
    edge = c == 2 and a == 3
    g, low = a-c, a-h
    b0 = a+h-int(edge)
    w = b0-t
    p = max(q, w)
    assert 0 <= w <= p <= n-t
    periods = (D,)*M+ds
    triples = [[] for _ in periods]
    for i in range(1, g+1):
        last = 2*g+i if i <= c else D+low+i-c
        triples[i-1] = [i, g+i, last]
    for i in range(1, low+1):
        j = i+int(c != 2 or (c == 2 and p > q and p <= 2))
        if c == 0 and low == r and i == r:
            j += 1
        triples[D-a+i-1] = [D+i, 2*D+j]
    for j in range(1, h+1):
        triples[D-h+j-1] = [D+K-z+j]
    for j in range(1, b0+1):
        if edge and j <= 2:
            triples[D+j-1] = [D, 3*D] if j == 1 else [2*D]
        elif j <= c:
            triples[D+j-1] = [D+3 if tiny else 2*D-2*r+j]
        elif j == c+1 and j <= 2:
            triples[D+j-1] = [2*D+1]
        elif j == 2:
            triples[D+j-1] = [2*D+min(r+1, low+2)]
        else:
            triples[D+j-1] = [3*D-2*r+j]
    used = {x for ts in triples for x in ts}
    x = [i for i in range(1, D+1) if D+i not in used]
    y = [i for i in range(1, D+1) if 2*D+i not in used]
    assert len(x) == len(y) == D-2*a+c
    for j, (u, b) in enumerate(zip(x, y), 1):
        assert b <= u <= 2*a-c+j-int(edge)
        triples[g+j-1] = [2*a-c+j-int(edge), D+u, 2*D+b]
    # Give the first d common-style triples to the deactivated exceptions.
    triples[:D-a] = triples[d:D-a]+triples[:d]
    # Outer ranks here are one-based. Build the tail by rounds.
    tail = list(range(D+t, D+t+p))
    tail += list(range(D-h, D-h+z))
    tail += list(range(D-a, D-h))
    tail += list(range(D-h+z, D))
    if tiny:
        tail.append(D)
    tail += list(range(D+t+p, D+n))
    tail += list(range(D+int(tiny or edge), D+t))
    tail += list(range(D+b0, D+n))
    tail += list(range(D-h, D))
    tail += list(range(D, D+n))
    assert len(tail) == 3*n
    for day, label in enumerate(tail, 3*D+1):
        triples[label].append(day)
    verify(D, r, ds, triples)
    if not chain:
        return triples
    # Move the first donors onto late common thirds to initialize.
    pivot = 3*D+max(v, w)
    donors = range(D+int(edge), D+t)
    assert y[-len(donors):] == list(range(D-t+1, D+1-int(edge)))
    replay_chain(periods, triples, M, donors, pivot, observe)
    return triples


def replay_chain(periods, triples, M, donors, pivot, observe):
    count = len(donors)
    start = [ts.copy() for ts in triples]
    for j, donor in enumerate(donors):
        start[donor][1] = start[M-count+j].pop()
    for i in range(count+1):
        anchors = [ts[1] for ts in start]
        occupied = [x for ts in start for x in ts]
        assert len(set(occupied)) == len(occupied) == 3*len(periods)-count+i
        assert all(0 < b-x <= e for ts, e in zip(start, periods)
                   for x, b in zip([0]+ts, ts))
        forced = sum(b <= pivot for _, b in windows(periods, anchors))
        assert forced == pivot+count-i
        assert deficiency(periods, anchors) == count-i
        if observe is not None:
            observe(count-i, tuple(map(tuple, start)))
        if i < count:
            donor = donors[i]
            start[M-count+i].append(start[donor][1])
            start[donor][1] = triples[donor][1]
    assert start == triples


def run():
    stats = Counter()
    rng = Random(201215)
    def check(D, r, ds, category, full=True):
        t, v, q, c, a, h, z, K = parameters(D, r, ds)
        d = r-a
        w = a+h-int(c == 2 and a == 3)-t
        if c == 2 and a == 3:
            stats['three active boundary'] += 1
        if c == 1 and a == 2:
            stats['two active boundary'] += 1
        if ds[-1] > 3*(D-r+len(ds))-3:
            stats['unpeeled'] += 1
        construct(D, r, ds, full)
        stats[category] += 1
        stats['chain' if full else 'word only'] += 1
        stats['c='+str(c)] += 1
        if ds[r:r+2] == (2*D+1,)*2:
            stats['strict'] += 1
        for key, yes in [('positive d', d), ('positive h', h), ('positive z', z),
                         ('positive v', v), ('positive w', w), ('v>w', v > w)]:
            if yes:
                stats[key] += 1
    for D in range(7, 31):
        construct(D, 1, (3*D,)*3)
        stats['r=1'] += 1
        stats['chain'] += 1
    example = []
    construct(84, 12, (85,)*2+(169,)*12+(256,)*12,
              observe=lambda gap, ts: example.append((gap, ts)))
    assert [j for j, _ in example] == list(range(10, -1, -1))
    assert example[0][1][72:74] == ((1, 10, 19), (2, 11, 95))
    for idx, offset in [(0, 243), (-1, 267)]:
        assert [ts[1] for ts in example[idx][1][84:94]] == list(range(offset, offset+10))
    for D in range(21, 45):
        check(D, 2, (2*D+1,)*4+(100*D,), 'small')
        check(D, 3, (2*D,)*5+(100*D,)*2, 'small')
        check(D, 3, (2*D,)*5+(3*D-1, 100*D), 'small')
    for i in range(1, 31):
        r = 6*i+6
        D = 7*r
        ds = (D+i,)*i+(2*D+1,)*(r-i+2)+(3*D+2,)*(r-1)
        assert peel(D, r, ds)[0] == ds
        check(D, r, ds, 'previous obstruction')
    for r in range(12, 60):
        D = 7*r
        ds = (D+1, D+1)+(2*D+1,)*r+(3*D+4,)*r
        if sum(F(D, e) for e in ds) <= r:
            assert peel(D, r, ds)[0] == ds and 3*ds[0] < 3*D+5
            assert not initialize(D, r, ds, model(D, r, ds), Counter())
            check(D, r, ds, 'no old tail reachable')
    for _ in range(18000):
        r = rng.randint(2, 36)
        D = rng.randint(7*r, 12*r)
        m = rng.randint(1, r)
        T = 3*(D+r+m)
        j = rng.randrange(5)
        A = [2*D, 2*D+1, 2*D+r, 2*D+r+1, 3*D-2*r+2][j]
        E = [A, rng.choice([A, 3*D-2*r+2])]
        cap = rng.choice([3*D-2*r, 3*D, 3*D+rng.randint(1, m+r), T-3])
        E += [max(3*D-2*r+2*i-1, cap) for i in range(3, r+m+1)]
        if rng.randrange(3) == 0:
            del E[rng.randint(2, len(E)-1):]
            E += [100*D]*(r+m-len(E))
        cuts = [D+1, D+m, (3*D+r)//2, 2*D-1, 2*D, A]
        middle = sorted(rng.choice(cuts) for _ in range(rng.randrange(r+1)))
        middle += [rng.choice([2*D-1, 2*D, A])]*(r-len(middle))
        ds = tuple(sorted(middle)+E)
        if sum(F(D, e) for e in ds) <= r:
            check(D, r, ds, 'seeded', stats['seeded'] < 300)
    for _ in range(6000):
        r = rng.randint(3, 30)
        D = rng.randint(7*r, 13*r)
        m = rng.randint(r+1, (5*r-1)//2)
        E = sorted(rng.randint(2*D, 3*D-2*r+2) for _ in range(2))
        E += sorted(rng.randint(3*D-2*r+5, 10*D) for _ in range(r+m-2))
        E = [max(e, 3*D-2*r+2*i-1) if i > 2 else e for i, e in enumerate(E, 1)]
        ds = tuple(sorted(rng.randint(D+1, E[0]) for _ in range(r))+E)
        if sum(F(D, e) for e in ds) <= r:
            check(D, r, ds, 'wide', stats['wide'] < 150)
    print(dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    run()
