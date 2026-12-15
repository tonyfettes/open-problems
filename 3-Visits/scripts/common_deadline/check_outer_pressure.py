#!/usr/bin/env python3
"""Three rows with paired columns. No compressed reservation solver needed."""
from collections import Counter
from fractions import Fraction as F
from random import Random

# Standalone verifier. The calendar construction itself needs no matching.
def verify(D, r, ds, triples):
    periods = (D,)*(D-r)+ds
    assert len(periods) == len(triples)
    seen = bytearray(3*len(periods)+1)
    for period, days in zip(periods, triples):
        assert len(days) == 3
        prev = 0
        for day in days:
            assert prev < day <= min(prev+period, len(seen)-1)
            assert not seen[day]
            seen[day] = 1
            prev = day
    assert sum(seen) == 3*len(periods)


def windows(periods, anchors):
    T = 3*len(periods)
    assert len(set(anchors)) == len(anchors)
    for period, anchor in zip(periods, anchors):
        yield max(1, anchor-period), min(period, anchor-1)
        yield anchor, anchor
        yield anchor+1, min(T, anchor+period)


def deficiency(periods, anchors):
    # Match jobs in right-endpoint order to the first unoccupied day.
    # A successor structure skips contiguous occupied segments.
    T = 3*len(periods)
    succ = list(range(T+2))

    def free(x):
        while x != succ[x]:
            succ[x] = succ[succ[x]]
            x = succ[x]
        return x

    missed = 0
    for lo, hi in sorted(windows(periods, anchors), key=lambda pair: pair[1]):
        day = free(lo)
        if day > hi:
            missed += 1
        else:
            succ[day] = free(day+1)
    return missed


def pressure(D, r, ds):
    n = len(ds)-r
    assert D >= 7*r and r >= 1 and r < n and 2*n < 7*r
    assert ds == tuple(sorted(ds)) and ds[0] > D and 2*D <= ds[r]
    s = [x-D for x in ds[:r]]
    E = ds[r:]
    t, v = max((j-max(0, e-3*D), max(0, e-3*D)) for j, e in enumerate(E, 1))
    if t <= 0:
        return s, E, 0, 0, 0, 0, 0
    q = max(j-t for j, e in enumerate(E, 1) if e <= 3*D+3*r+j-t)
    L = sum(x >= D for x in s)
    a = 0
    least = 10*D
    for i in range(r-1, -1, -1):
        least = min(least, s[i]-i)
        if least+i >= 1 and s[i] >= max(q, q+t-r+i-L):
            a = r-i
    return s, E, t, v, q, L, a


def core(D, r, ds, stats, chain=False, padding=0):
    s, E, t, v, q, L, a = pressure(D, r, ds)
    n = len(E)
    W = sum(F(3*x, D+x) for x in s)
    cost = sum(F(3*D, x) for x in E[:n-padding])
    assert W >= cost >= t+F(3*q, 4) and q+t < 3*r
    if not t:
        stats["no pressure"] += 1
        triples = [[i, D+i, 2*D+i] for i in range(1, D+1)]
        triples.extend([3*D+i, 3*D+n+i, 3*D+2*n+i] for i in range(1, n+1))
        verify(D, r, ds, triples)
        return triples
    # Check the lower bound on outer cost.
    assert (3*D-t)*(3*D+3*r+q) >= 3*D*(3*D+v)
    assert cost >= t+F(3*D*q, 3*D+3*r+q)
    h = max(0, t-a)
    # Reduce a only in the large surplus case.
    if 2*a > 3*t:
        while 2*a > 3*t+1 and s[r-a] < a-t-t//2:
            a -= 1
    d = r-a
    z0 = max(0, h-L)
    assert h <= a and all(x <= 3*r for x in s[:d])
    u = sum(x < max(2*a, q+a) for x in s[d:])
    w = max(a-t, 0)
    e = min(w, t//2)
    extra = w-e
    odd = t-2*e if extra else 0
    if extra:
        u = a
        p = 0
    else:
        p = max([0]+[j-2*e-max(0, b-2*D-u) for j, b in enumerate(E[:t], 1)])
    # e columns each hold a pair of outer tasks, p hold an outer
    # and a middle. h remaining high middle tasks share rows 2 and 3.
    g, m = t-2*e-p-h-odd, h+p
    assert g >= 0 and a == g+3*e+p+odd+extra
    low = a-m
    C = (D+q+1)//2
    G = sum(x >= C+2*a for x in s[d:])
    f = min(G, h) if p else 0
    z = max(0, m-G) if p else z0
    J = f+z
    K = (D+q+u+J+1)//2
    ctx = (D, r, ds, t, q, a, h, u, p, G, f, z)
    assert u <= low and all(b >= K for b in s[r-m:]), ctx
    if not extra and p:
        assert all(s[-i] >= C+2*a for i in range(1, min(G, m)+1))
    if not extra and h:
        for j in range(1, h+1):
            assert E[a+j-1] >= 2*D+g+u+j
            Z = 0 if p else z0
            assert E[a+j-1] >= 2*D+min(K, D+q+u+j+Z-s[-j])
    if not extra:
        assert sum(F(3*x, D+x) for x in s[:d+u]) <= (
            F(2*u, 3)+F(3*(d+u)*q+3*d*z0, 7*r))
        if p:
            j0 = max(j for j, b in enumerate(E[:t], 1)
                     if j-2*e-max(0, b-2*D-u) == p)
            delta = F(3*(u+j0-p-2*e), 4*D)
            assert cost >= t+F(3*q, 4)+j0*(F(1, 2)-delta)
    stats['covered'] += 1
    stats['large surplus' if extra else 'edge columns' if e else 'no surplus'] += 1
    if odd:
        stats['odd'] += 1
    stats['t vs r '+('<' if t < r else '=' if t == r else '>')] += 1
    for name, test in [('pairs', p), ('cross', h), ('both', p*h), ('all paired', p == t),
                       ('urgent', u), ('no pairs, short cross', not p and z0),
                       ('paired, short cross', p and G < h), ('short pair', p and z),
                       ('early tail firsts', v), ('discarded', d)]:
        if test:
            stats[name] += 1
    # Lists use zero-based labels. Row offsets and ranks are one-based.
    triples = [[] for _ in range(D+n)]
    for i in range(1, e+1):
        triples[i-1] = [i, e+i, 2*e+i]
        x = D-e+i
        triples[D+i-1] = [x, 2*D+x]
        triples[D+e+i-1] = [D+x]
    if odd:
        triples[e] = [3*e+1, 3*e+2, D-e]
        triples[D+t-1] = [2*D-e]
        triples[D+t] = [3*D-e]
    for i in range(1, extra-odd+1):
        base = 3*e+2*odd
        triples[e+odd+i-1] = [base+i, a+i, D+a+i]
        triples[D+t+odd+i-1] = [2*D+a+i]
    for i in range(1, g+1):
        triples[e+i-1] = [3*e+i, 3*e+g+i, D+u+i]
    for i in range(1, u+1):
        triples[D-a+i-1] = [D+i, 2*D+i]
    for j in range(1, g+1):
        triples[D+2*e+p+j-1] = [2*D+u+j]
    occupied = set()
    last = g+u
    for j in range(1, h+1):
        tail = q+u+j if p else q+u+(z0+j if j <= L else j-L)
        x = max(last+1, D+tail-s[-j])
        assert x <= min(s[-j], E[a+j-1]-2*D, K), ctx
        if p and j <= f:
            assert x <= C-a
        triples[D-j] = [D+x]
        triples[D+a+j-1] = [2*D+x]
        occupied.add(x)
        last = x
    # High ranks h+1,...,m share columns with outer ranks 2e+1,...,2e+p.
    for i in range(1, p+1):
        j = h+i
        x = C-a+i if j <= G else K-m+j
        assert x > 2*g+3*e and x not in occupied and x <= s[-j], ctx
        triples[D-j] = [D+x]
        triples[D+2*e+i-1] = [x, 2*D+x]
        occupied.add(x)
    # The two lower rows have identical occupied columns.
    rest = (x for x in range(g+u+1, 2*g+3*e+1) if x not in occupied)
    for i in range(u+1, low+1):
        x = next(rest)
        triples[D-a+i-1] = [D+x, 2*D+x]
    used = {x for ts in triples for x in ts}
    first = [i for i in range(1, D+1) if i not in used]
    second = [i for i in range(1, D+1) if D+i not in used]
    fixed = e+g+extra
    assert len(first) == len(second) == D-a-fixed
    for j, (x, y) in enumerate(zip(first, second), fixed):
        assert y <= x and 2*D+y not in used
        triples[j] = [x, D+y, 2*D+y]
    triples[:D-a] = triples[d:D-a]+triples[:d]
    q1 = max(q, extra)
    # Tail rounds, with high ranks in decreasing deadline order.
    tail = list(range(D+t, D+t+q1))+list(range(D-a, D-a+u))
    if p:
        early = list(range(1, f+1))+list(range(G+1, m+1))
        late = list(range(h+1, min(G, m)+1))
    else:
        early = list(range(L+1, h+1))+list(range(1, min(L, h)+1))
        late = []
    tail += [D-j for j in early]
    tail += list(range(D-a+u, D-m))
    tail += [D-j for j in late]
    tail += list(range(D+t+q1, D+n))
    donors = list(range(D+e, D+2*e))+list(range(D+2*e+p, D+t))
    tail += donors+list(range(D+t+extra, D+n))
    tail += list(range(D-m, D))+list(range(D, D+n))
    assert len(tail) == 3*n
    for day, label in enumerate(tail, 3*D+1):
        triples[label].append(day)
    verify(D, r, ds, triples)
    if chain:
        # Reverse the releases. Each steal affects exactly one anchor.
        stats['chains'] += 1
        periods = (D,)*(D-r)+ds
        anchors = [b for _, b, _ in triples]
        count = len(donors)
        for i in range(count+1):
            if i:
                label = donors[i-1]
                missing = D-r-count+i-1
                assert triples[missing][-1] == 3*D-e-odd-count+i
                anchors[label] = triples[missing][-1]
                x, _, y = triples[label]
                assert 0 < anchors[label]-x <= periods[label]
                assert 0 < y-anchors[label] <= periods[label]
            P = 3*D+max(v, extra)
            assert sum(y <= P for _, y in windows(periods, anchors)) == P+i
            assert deficiency(periods, anchors) == i
    return triples


def schedule(D, r, ds, stats=None, chain=False):
    """Sorted integer exceptions. Return triples indexed by task, dates from 1.

    chain=True also checks the padded core's anchor path. The final word
    is independently verified after removing padding and restoring the suffix.
    """
    if stats is None:
        stats = Counter()
    assert r >= 1 and D >= 7*r and tuple(sorted(ds)) == ds
    assert all(d > D for d in ds)
    assert len(ds) <= r or ds[r] >= 2*D
    assert sum(F(D, d) for d in ds) <= r
    k = len(ds)
    while 2*k >= 9*r:
        assert ds[k-1] >= 3*(D-r+k)-2
        k -= 1
    if k < len(ds):
        stats['peeled'] += 1
    if k <= r:
        size = D-r+k
        triples = [[j, size+j, 2*size+j] for j in range(1, size+1)]
        stats['three rounds'] += 1
    else:
        # Placeholders have zero density contribution and are removed below.
        padding = max(0, 2*r+1-k)
        big = max(ds[k-1], 20*D)
        triples = core(D, r, ds[:k]+(big,)*padding, stats, chain, padding)
        if padding:
            stats['padded'] += 1
            triples = triples[:-padding]
            days = [0]*(3*(len(triples)+padding)+1)
            for ts in triples:
                for day in ts:
                    days[day] = 1
            for day in range(1, len(days)):
                days[day] += days[day-1]
            triples = [[days[x] for x in ts] for ts in triples]
    for _ in range(k, len(ds)):
        x = 3*len(triples)
        triples.append([x+1, x+2, x+3])
    verify(D, r, ds, triples)
    return triples


def test():
    from itertools import combinations_with_replacement
    rng = Random(832135)
    cases, stats = Counter(), Counter()

    def check(name, D, r, ds, chain):
        if sum(F(D, d) for d in ds) > r:
            return
        cases[name] += 1
        b = len(ds)-r
        while b > 0 and ds[r+b-1] >= 3*D-2*r+2*b-1:
            b -= 1
        cases['b>=3'] += b >= 3
        cases['b=3'] += b == 3
        schedule(D, r, ds, stats, chain)

    for r in range(1, 5):
        D = 7*r
        alphabet = (D+1, 3*D//2, 2*D-1, 2*D, 2*D+1, 3*D-r, 3*D+1, 50*D)
        for k in range(r, 2*r+3):
            for ds in combinations_with_replacement(alphabet, k):
                if k > r and ds[r] < 2*D:
                    continue
                check('grid', D, r, ds, cases['grid'] % 41 == 0)
    for r in range(3, 61):
        D = 7*r
        # At density one all outer tasks can pair, with no donors left.
        check('boundary', D, r, (2*D,)*(2*r), True)
        check('boundary', D, r, (D+1,)+(2*D,)*(2*r-3)+(100*D,)*(4*r), True)
        check('boundary', D, r, (2*D,)*r+(2*D+1,)*3+(3*D+1,)*(r-2), True)
        check('boundary', D, r, (D+1,)*2+(2*D,)*(r-2)+(2*D+1,)*3+(3*D,)*(r-1), True)
        check('boundary', D, r, (2*D-1,)*r+(2*D,)*(r-1)+(100*D,)*2, True)
        # A short cross task and a short paired task compete for tail dates.
        check('boundary', D, r, (12*r,)*r+(2*D,)+(3*D,)*r, True)
        check('boundary', D, r, (3*D,)*(3*r), True)
        check('boundary', D, r, (3*D+1,)*(3*r), True)
        check('boundary', D, r, (4*D,)*(3*r), True)
    check('boundary', 182, 26, (208, 234)+(325,)*24+(365,)*19+(547,)+(91000,)*35, True)
    for _ in range(24000):
        r = rng.randint(2, 32)
        D = rng.randint(7*r, 14*r)
        n = rng.randint(1, (7*r-1)//2)
        t = rng.randint(1, min(n, 2*r))
        b = rng.randint(1, t)
        e = rng.choice([2*D, 2*D+1, 2*D+rng.randint(1, 2*r),
                        5*D//2, 3*D-1, 3*D+1])
        E = [e]*b+[rng.randint(min(e, 3*D), 3*D+1)]*(t-b)
        q = rng.randint(0, n-t)
        E += [3*D+q]*q+[100*D]*(n-t-q)
        E.sort()
        u = rng.randint(0, r//2)
        mid = [rng.randint(D+1, D+2*r) for _ in range(u)]
        mid += [rng.choice([E[0], 2*D, 2*D-1, (3*D+q+r)//2,
                            rng.randint(D+1, E[0])])]*(r-u)
        ds = tuple(sorted(mid)+E)
        check('seeded', D, r, ds, cases['seeded'] % 29 == 0)
    print('total', sum(cases[x] for x in ('grid', 'seeded', 'boundary')))
    print('instances', dict(cases))
    print('branches', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    test()
