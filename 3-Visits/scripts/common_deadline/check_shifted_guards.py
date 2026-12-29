#!/usr/bin/env python3
"""Construct and audit the three rows in shifted_guards.md (assertions on)."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'mixed_horizon'))
from check_mixed_horizon import construct, density
from check_second_visit_exchange import audit, core, restore


def build(D, r, exc, events):
    """Surviving exceptions at T > 3D. Return visits before thinning."""
    k = max(i-max(0, d-3*D) for i, d in enumerate(exc, 1))
    q, t = len(exc)-k, k-r
    assert sum(max(F(2*D, x), F(2, 3)) for x in exc[:k])+F(q, 2) <= 2*r
    assert t > 0 and all(d >= 3*D+j for j, d in enumerate(exc[k:], 1))
    s = [min(D, d-D) for d in exc[:k]]
    b, least = k, D
    for i in reversed(range(k)):
        least = min(least, s[i]-i)
        if least+i >= 1 and s[i] >= q:
            b = i
    a = r-b
    beta = F(1, 2)-F(2*b, D)
    assert 0 < a and t <= 2*a and 3*beta*q <= 2*(2*a-t)
    late = [[3*D+j] for j in range(1, q+1)]
    deduction = 0
    if b:
        events['inactive'] += 1
        I = next(i for i in range(k-b+1) if s[b+i-1] <= max(i, q-1))
        assert I < q or 3*I <= 4*a
        if I >= q:
            deduction = I
    if a >= 2*t:
        events['rounds'] += 1
        early = [[3*i+1, 3*i+2, 3*i+3] for i in range(t)]
        fixed = [[j, D+j, 2*D+j] for j in range(3*t+1, D+1)]
        shifted = [[D+i, 2*D+i, 3*D+q+i] for i in range(1, 3*t+1)]
        return early+fixed+shifted+late

    ds = exc[b:k]
    s = s[b:]
    cost = [max(F(2*D, x), F(2, 3)) - (F(2*b, D+deduction) if i < deduction else 0)
            for i, x in enumerate(ds)]
    assert sum(cost)+beta*q <= 2*a
    w, H = max(a-t, 0), max(t-a, 0)
    u = sum(x < a for x in s)
    E = ds[a:]
    C0 = max(i-max(0, d-2*D-u) for i, d in enumerate(E, 1))
    C = max(w, C0)
    P, g = C-w, t-C-H
    m, G = 2*a-t, 2*a-t-P
    R = G+g+H+P
    A = a+C
    assert u <= G and g >= H and A == G+2*P+H and R <= 2*a
    assert all(d >= 2*D+u+i for i, d in enumerate(E[C:], 1))
    avail = [i for i in range(G) if 2*s[i] >= D]
    M = len(avail)
    L = min(P, M)
    z = max([0]+[i for i in range(1, g+1) if E[C+i-1] < 2*D+u+L+H+i])
    U = u+z
    ell = sum(x < D for x in s[A-H:A])
    events['paired' if P else 'no pairs'] += 1
    if q:
        events['late singles'] += 1
    if H:
        events['crossing'] += 1
        if 0 < ell < H:
            events['both crossings'] += 1
    pairs = [(D-s[G+2*i], D-s[G+2*i+1]) for i in range(P)]
    positive = sum(x > 0 for x, _ in pairs)
    if P:
        y = next(i for i in range(t-C+1) if ds[A+i-1] <= 2*D+u+i)
        plus = sum(x <= 2*D for x in ds[:A])
        Ls = [max(c-1, 0) for c in cost[:A]]
        assert (sum(Ls)+beta*q+F(H+y, 3)
                <= F(G, 3)+F((A+y-plus)*(u+y), 2*D+u+y))
        assert 3*beta*q+H <= M
        assert all(D-2*x >= 2*i+U+2*(q+H)
                   for i, (x, _) in enumerate(pairs[:positive], 1))
        if H and ell:
            assert 2*s[A-H]-D >= 2*(P+1)+U+2*(q+H)
    elif ell:
        assert 2*s[A-H] >= D+q+u+ell
    rows = [[] for _ in ds]
    # Crossings share a column with one of the last H early tasks.
    cross = set()
    last = g+u
    for j in range(1, H+1):
        rank = j if P else (j+ell-1) % H+1
        tau = q+u+rank
        x = max(last+1, D-s[A-j]+tau)
        assert x <= s[A-j] and 2*D+x <= E[a+j-1]
        if P:
            assert 2*x <= D+U
        rows[A-j] = [D+x, 3*D+tau]
        rows[2*a+j-1] = [2*D+x]
        cross.add(x)
        last = x

    insert = M < positive and 2*(w+P) < a and H+M <= g
    if insert:
        events['insert mode'] += 1
    J = max(G+H, g+u+M, m) if insert else G+g
    assert J <= G+g and J >= 3*w+g and J >= g+u+L
    B = J+H+P+q+H
    paths = []
    if positive <= M:
        paths = [(True, guard, [i]) for i, guard in enumerate(avail[:positive])]
    else:
        assert sum(Ls[G-M:G+2*P])+beta*q+F(H, 3)+F(M*u, D) <= F(M, 3)
        assert M*max(0, F(B, D)-F(3, 8)) <= beta*q+F(H, 3)+F(M*u, D)
        endpoint = 0
        for guard in avail:
            if endpoint == positive:
                break
            start, budget = endpoint, s[guard]-B
            while endpoint < positive and pairs[endpoint][0] <= budget:
                budget -= pairs[endpoint][0]
                endpoint += 1
            special = start == endpoint
            if special:
                endpoint += 1
            paths.append((special, guard, range(start, endpoint)))
        assert endpoint == positive
    paths.sort(key=lambda x: not x[0])
    if any(len(path) > 1 for _, _, path in paths):
        events['multi-step'] += 1
    promoted = [i for _, i, _ in paths]+avail[len(paths):L]
    av_order = promoted+avail[L:]
    order = (list(range(u))+list(range(A, A+z))+promoted+list(range(A+z, A+g))
             +list(range(u, G-M))+avail[L:])
    assert len(order) == G+g and len(set(order)) == len(order)
    # Put the special steps beyond the initial columns.
    steps = {}
    taken = cross.copy()
    for j, (special, guard, path) in enumerate(paths, 1):
        if special:
            events['special'] += 1
            p = (D+U)//2+j
            assert p not in taken and p > 2*a
            steps[path[0]] = p
            taken.add(p)
    if any(not special for special, _, _ in paths):
        # Skip q+H empty columns after the initial J places.
        x = 0
        for _ in range(J+q+H):
            x += 1
            while x in taken:
                x += 1
        for special, guard, path in paths:
            if special:
                continue
            y = x
            for i in path:
                y += pairs[i][0]
                while y in taken:
                    y += 1
                assert y <= s[guard]
                steps[i] = y
                taken.add(y)
    p = D
    for i in range(positive, P):
        while p in taken:
            p -= 1
        assert p > 2*a and p >= q+H+m
        taken.add(p)
        steps[i] = p
    columns = [x for x in range(1, D+1) if x not in taken][:G+g]
    assert len(columns) == G+g and (not columns or columns[-1] <= R)
    if columns and any(x < columns[-1] for x in steps.values()):
        events['step inside'] += 1
    keys = {}
    for i, x in zip(order, columns, strict=True):
        if i < G:
            keys[i] = x
        else:
            rows[i] = [2*D+x]
    shift = H + (M if insert else 0)
    shift = max(0, shift-2*w)
    for i in range(G-M):
        x = i+1+(shift if i >= u else 0)
        assert x in columns and x <= s[i]
        rows[i] = [D+x]
    for i, label in enumerate(av_order):
        x = columns[G+g-M+i]
        assert x >= U+i+1
        rows[label] = [D+x]
    pair_keys = {}
    for _, guard, path in paths:
        y = keys[guard]
        for i in path:
            pair_keys[i], y = y, steps[i]
        keys[guard] = y
    for i in range(positive, P):
        pair_keys[i] = steps[i]
    for i, (x, y) in enumerate(pairs):
        p, prev = steps[i], pair_keys[i]
        assert prev+x <= p <= D-y
        rows[G+2*i] = [p, 2*D+prev]
        rows[G+2*i+1] = [D+p]
    for i in range(G):
        rows[i].append(2*D+keys[i])
    tail = [(y, i) for i, y in keys.items()]+[(y, G+2*i+1) for i, y in pair_keys.items()]
    assert len(set(y for y, _ in tail)) == m
    for j, (y, i) in enumerate(sorted(tail), 1):
        assert (j <= u) == (i < u) and j <= y
        rows[i].append(3*D+q+j+(0 if j <= u else H))
    left = [G+2*i for i in range(P)]+list(range(A, a+t))
    left += [G+2*i+1 for i in range(P)]+list(range(A-H, A))
    for j, i in enumerate(left, 1):
        rows[i].append(3*D+q+H+m+j)

    # Common visits occupy the sorted complements.
    step_set = set(steps.values())
    first = [x for x in range(1, D+1) if x not in step_set]
    retire = sorted(set(columns) - {rows[i][0]-D for i in range(G)})
    assert len(retire) == g
    common = [[i, w+i, 2*w+i] for i in range(1, w+1)]
    for i, x in enumerate(retire):
        common.append([3*w+i+1, first[3*w+g+i], D+x])
    free = sorted(set(first)-cross-set(columns))
    for x, y in zip(first[3*w+2*g:], free, strict=True):
        assert y <= x
        common.append([x, D+y, 2*D+y])
    assert len(common) == D-a
    return common+rows+late


def check(D, r, exc, events, replay=True):
    assert 0 < 4*r <= D and exc == sorted(exc) and min(exc) > D
    ds = [D]*(D-r)+exc
    mass = density(ds)
    assert mass <= 1
    if mass == 1:
        events['density one'] += 1
    events['profiles'] += 1
    counts, tail = core(ds)
    if sum(counts) <= 3*D:
        events['old horizon'] += 1
        if replay:
            construct(ds, Counter())
        return
    active = exc[:sum(x > 0 for x in counts)-D+r]
    assert 5*sum(counts) <= 18*D
    rows = build(D, r, active, events)
    used = sum(map(len, rows))
    audit([tuple(row) for row in rows], ds[:len(rows)], list(map(len, rows)))
    assert used >= sum(counts)
    rows += [[] for _ in range(len(ds)-len(rows))]
    subset = [row[:n] for row, n in zip(rows, counts, strict=True)]
    rank = {t:i for i,t in enumerate(sorted(x for row in subset for x in row), 1)}
    short = [tuple(rank[x] for x in row) for row in subset]
    audit(short, ds, counts)
    if replay:
        restore(ds, short, tail, Counter())
        events['restored'] += 1


def grid(limit):
    """A finite grid at the boundary D=4r, not all integer profiles."""
    for r in range(1, limit+1):
        D = 4*r
        values = sorted({D+1, D+r, 3*D//2, 2*D-1, 2*D, 2*D+1, 5*D//2, 3*D, 3*D+1})
        costs = {d: F(D, d) for d in values}
        for k in range(r+1, 3*r+1):
            for exc in combinations_with_replacement(values, k):
                if sum(costs[d] for d in exc) <= r:
                    yield D, r, list(exc)


def sampled(trials):
    rng = Random(32107)
    for _ in range(trials):
        r = rng.randint(2, 75)
        D = rng.choice([4*r, 4*r, 4*r+rng.randrange(5), rng.randint(4*r, 7*r)])
        choices = [D+1, D+r, 3*D//2, 3*D//2+1, 2*D-1, 2*D, 2*D+1,
                   2*D+r, 5*D//2, 3*D, 3*D+1, 3*D+r]
        xs = [rng.choice(choices) if rng.random() < .7 else rng.randint(D+1, 3*D+2*r)
              for _ in range(rng.randint(1, 7))]
        exc, left = [], F(r, D)
        while left > 0:
            d = rng.choice(xs)
            size = min(int(left*d), rng.randint(1, 2*r))
            if not size:
                break
            exc += [d]*size
            left -= F(size, d)
        if left:
            d = -(-left.denominator//left.numerator)
            if d < 4*D:
                exc.append(max(D+1, d))
        yield D, r, sorted(exc)


def main():
    if not __debug__:
        raise RuntimeError('Verification requires Python assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=3)
    parser.add_argument('--trials', type=int, default=2000)
    parser.add_argument('--stride', type=int, default=100,
                        help='replay restorations every Nth random profile')
    args = parser.parse_args()
    assert args.stride >= 1
    examples = [
        (12, 3, [23]*5+[36]),
        (232, 58, [343]*11+[463]*70+[601]*40),
        (96, 24, [186]*19+[288]*42),
        (84, 12, [167]*18+[170]+[252]*6+[253]),
        (84, 12, [144]*12+[168]+[252]*12),
        (28, 7, [44]*7+[55]*5),
        (60, 3, [84]+[105]*4),
    ]
    for name, cases in [('examples', examples), ('grid', grid(args.limit)),
                        ('sample', sampled(args.trials))]:
        events = Counter()
        for i, (D, r, exc) in enumerate(cases):
            try:
                check(D, r, exc, events, name != 'sample' or i % args.stride == 0)
            except AssertionError:
                print('Failed', name, i, D, r, Counter(exc))
                raise
        if name == 'examples':
            assert events['step inside'] and events['both crossings'] and events['multi-step']
        print(name, dict(sorted(events.items())), flush=True)


if __name__ == '__main__':
    main()
