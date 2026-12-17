#!/usr/bin/env python3
"""Calendars for wide_rows.md. Run from the repository root with Python 3.10+."""

import argparse
from bisect import bisect_left
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate
from random import Random

from check_extra_horizon import flexible
from check_mixed_horizon import density
from check_second_visit_exchange import audit, core, restore


def charge(w, pairs):
    return sum((max(0, F(2, 3) - F(w, d)) for d in pairs[-11:]), F())


def permutations(ids, value):
    """Insert the negative allowances by cumulative capacities."""
    ordered = sorted(ids, key=value)
    short = [i for i in ordered if value(i) < 0]
    if not short:
        return [ordered] * 3
    cols = ordered[len(short):][::-1]
    q = -value(short[0])
    caps = list(accumulate((value(i) for i in cols), initial=0))
    target = caps[2*q-1] - q + 1
    cuts = []
    for i in short:
        target -= value(i)
        pos = bisect_left(caps, target)
        assert 2*q <= pos <= len(cols)
        cuts.append(pos)
    rows = []
    for j in range(3):
        row, start = [], 0
        for i, end in zip(short, cuts):
            cut = end + j*value(i)
            assert start <= cut <= len(cols)
            row.extend(cols[start:cut])
            row.append(i)
            start = cut
        rows.append(row + cols[start:])
    return rows


def boundaries(ordinary, double, singles, z):
    """Consume the opening and the two row boundaries. Lists are sorted."""
    q, c = len(double), len(singles)
    assert (q+z-c) % 3 == 0
    s, length = max(0, q+z-c)//3, max(0, c-q-z)//3
    retired = ordinary[:s]
    del ordinary[:s]
    pre = [i for i in retired for _ in range(3)] + singles[:c-2*length]
    second = singles[c-2*length:c-length] + double
    third = singles[c-length:] + double
    assert len(pre) == len(second)+z == len(third)+z
    return [pre, second, third]


def chain(ds, h, ordinary, double, singles, events):
    """A one-day shortage of a full row, with no ordinary endpoint."""
    if double:
        key = [double.pop()]*2
    else:
        key = singles[-2:]
        del singles[-2:]
    short = [i for i in ordinary if ds[i] < h]
    fixed = [i for i in ordinary if ds[i] == h]
    bd = boundaries(fixed, double, singles, 0)
    ends = list(accumulate((h-ds[i] for i in short), initial=1))
    assert short and len(ordinary) >= ends[-1]
    moved = key[0] == key[1] and 20*ds[key[0]] < 23*h
    if moved:
        assert not double and 20*ds[key[0]] < 23*h
        events['late boundaries'] += 1
    # Keep the missing last position implicit until the three rows are built.
    rows = [[None]*(len(short)+len(fixed)+1) for _ in range(3)]
    special = [[short[0]]+short, short+[key[0]], short[1:]+[key[1], -1]]
    for j, row in enumerate(rows):
        for x, task in zip(ends, special[j], strict=True):
            row[x-1] = task
        fill = iter(fixed)
        rows[j] = [next(fill) if i is None else i for i in row]
        cut = ends[-1] if moved else 0
        rows[j][cut:cut] = bd[j]
        assert len(rows[j]) == h
    return [i for row in rows for i in row if i != -1]


def bonus(ds, h, ordinary, double, singles, b, events):
    """Build the three lists for zero residue, including the two cut sizes."""
    total = sum(min(ds[i]-h, 1) for i in ordinary)
    bd = boundaries(ordinary, double, singles, 0)
    w = ds[0]
    spare = h-w
    fixed = ordinary[-spare:]
    del ordinary[-spare:]
    assert ds[fixed[0]] >= h

    def value(i):
        return min(ds[i]-h, 1)

    if 50*total >= h:
        events['direct'] += 1
        rows = permutations(ordinary, value)
        return [i for j in range(3) for i in bd[j]+rows[j]+fixed]

    j_end = (36 if b >= 2 else 26)*h//100
    events['bonus'] += 1
    if double:
        middle = [double[-1]]
        late = [double[-1]]
        if b >= 2 or len(bd[2]) == len(double):
            late.append(double[-2])
        else:
            late.append(singles[-1])
    else:
        middle, late = bd[1][-1:], bd[2][-2:]
    for i in middle:
        bd[1].remove(i)
    for i in late:
        bd[2].remove(i)
    assert len(middle) == 1 and len(late) == 2
    moves = [[], middle, late]
    # Start with the smallest allowances. Swap in the largest ones.
    left, right = ordinary[:j_end], ordinary[j_end:]
    net = sum(map(value, left)) + j_end
    for i in range(min(len(left), len(right))):
        if 50*net >= h:
            break
        net += value(right[-1-i]) - value(left[i])
        right[-1-i], left[i] = left[i], right[-1-i]
    assert 50*net >= h
    if left != ordinary[:j_end]:
        events['swaps'] += 1
    a = permutations(left, lambda i: value(i)+1)
    c = permutations(right, value)
    return [i for j in range(3) for i in bd[j]+a[j]+moves[j]+c[j]+fixed]


def positive(ds, h, r, k, kind, ordinary, double, singles, events):
    w = ds[0]
    width, z = h-k, 3*k-r
    events[kind] += 1
    low = [[], [], []]
    if kind == 'double':
        first, second, third = double[-3*z:-2*z], double[-2*z:-z], double[-z:]
        del double[-3*z:]
        low, end = [first, third, second], [second, first, third]
    elif kind == 'single':
        end = [singles[-3*z:-2*z], singles[-2*z:-z], singles[-z:]]
        del singles[-3*z:]
    else:
        end = [ordinary[-z:]]*3
        del ordinary[-z:]
    bd = boundaries(ordinary, double, singles, z)
    n = width-w
    fixed = ordinary[len(ordinary)-n:]
    del ordinary[len(ordinary)-n:]
    assert all(ds[i] >= width for i in fixed)

    def value(i):
        return min(ds[i]-width, 3*k+1)

    if low[0]:
        size = h//2 - len(bd[0])
        a, c = [], []
        for i, task in enumerate(ordinary):
            (a if (i+1)*size//len(ordinary) > i*size//len(ordinary) else c).append(task)
        assert len(a) == size
        first = permutations(a, value)
        last = permutations(c, value)
        rows = [first[j]+low[j]+last[j] for j in range(3)]
    else:
        rows = permutations(ordinary, value)
    return [i for j in range(3) for i in bd[j]+rows[j]+fixed+end[j]]


def calendar(ds, a, b, events):
    w = ds[0]
    c, p = len(ds)-a-b, w-a
    e = 2*b+c-3*p
    scale = e+max(p, 0)
    assert 5 <= e and 2*b+c >= 5 and 512*scale <= w
    assert charge(w, ds[a:a+b]) <= F(1, 4)
    m = bisect_left(ds, w+2*scale, 0, a)
    d = a-m
    singles = list(range(a+b, len(ds)))
    if d >= e:
        events['long'] += 1
        triples, pairs, one = flexible(w, a, b, e, Counter())
        word = [None]*(3*w+e)
        for i, row in enumerate(triples+pairs+one):
            for day in row:
                word[day-1] = i
        return word
    h = w+(e-d+2)//3
    r = 3*(h-w)-e+d
    ordinary, double = list(range(m)), list(range(m, a+b))
    tail = list(range(m, a))
    events['residue '+str(r)] += 1
    for k in range(h-w, 0, -1):
        z = 3*k-r
        if ds[ordinary[-z]] >= h+2*k:
            kind = 'ordinary'
        elif len(double) >= 3*z and 2*ds[double[-3*z]] >= 3*h+4*k:
            kind = 'double'
        elif len(singles) >= 3*z and ds[singles[-3*z]] >= 3*h:
            kind = 'single'
        else:
            continue
        return positive(ds, h, r, k, kind, ordinary, double, singles, events)+tail
    if r == 2 or (r == 1 and ds[m-1] > h):
        return positive(ds, h, r, 1, 'weak', ordinary, double, singles, events)+tail
    if r == 1:
        events['chain' if double else 'single chain'] += 1
        return chain(ds, h, ordinary, double, singles, events)+tail
    return bonus(ds, h, ordinary, double, singles, b, events)+tail

def test(ds, a, b, events, full=False):
    c = len(ds)-a-b
    assert ds == sorted(ds) and density(ds) <= 1
    counts, tail = core(ds)
    assert counts == [3]*a+[2]*b+[1]*c
    word = calendar(ds, a, b, events)
    rows = [[] for _ in ds]
    for day, task in enumerate(word, 1):
        assert 0 <= task < len(ds)
        rows[task].append(day)
    rows = list(map(tuple, rows))
    audit(rows, ds, counts)
    if full:
        restore(ds, rows, tail, Counter())


def alternating(ds, v, events):
    """Two tasks in a virtual column. See Section 6."""
    w = ds[0]
    h, e = w+v, 4*v
    assert len(ds) == w+2*v and v >= 1 and w >= 128*e
    assert ds[w-1] <= w+2*e and 20*ds[w] >= 39*w and ds[-1] <= 2*h
    if ds[w-e] >= w+e:
        events['long'] += 1
        return ([i for i in range(2*v) for _ in range(3)]
                + (list(range(2*v, w))+list(range(w, w+2*v)))*2
                + list(range(2*v, w)))
    g = (h+15)//16
    top = next((i for i in range((3*v-1)//2, 0, -1) if ds[w-3*i] >= h+2*i), 0)
    k = top or 1
    events['ordinary end' if top else 'virtual end'] += 1
    x = list(range(w+v, w+2*v))
    y = list(range(w, w+v))
    stop = w-3*k-g+int(not top)
    central = list(range(k, stop-g))
    front = list(range(stop-g, stop))
    assert ds[front[0]] >= h-top
    if top:
        tail = [list(range(stop, w))]*3
    else:
        assert ds[w-1] > h
        guard = list(range(stop, w-1))
        special = x.pop()
        last = guard[:1]+[special]+guard[1:]+[w-1]
        tail = [guard+[w-1, special], last, last]
    central += x

    def value(i):
        return (min(ds[i]-h, 2*top+1) if i < w else ds[i]//2-h) + k

    assert 3*sum(map(value, central)) >= k*h
    rows = permutations(central, value)
    word = [i for i in range(k) for _ in range(3)]
    for j in range(3):
        for i in front+rows[j]+tail[j]:
            word.append(i-v if j == 1 and i >= w else i)
        assert len(word) == 3*k+(j+1)*(h-k)
    return word+y


def check_alternating():
    events = Counter()

    def exercise(ds, v):
        w = ds[0]
        counts, tail = core(ds)
        assert counts == [3]*w+[2]*(2*v) and density(ds) <= 1
        word = alternating(ds, v, events)
        rows = [[] for _ in ds]
        for day, label in enumerate(word, 1):
            rows[label].append(day)
        restore(ds, list(map(tuple, rows)), tail, Counter())

    w = 12288
    exercise([w]+[w+6]*(w-65)+[w+7]*64+[2*w]*12, 6)
    w = 4096
    exercise([w]+[w+9]*(w-34)+[w+30]*33+[2*w]*16, 8)
    for v in (1, 2, 4, 8):
        w = 512*v
        h = w+v
        minimal = (39*w+19)//20
        for limit in [minimal, 2*w, 2*h]:
            # Include the endpoint configurations with the largest X demand.
            pairs = [minimal]*v+[limit]*v
            exercise([w]+[h+1]*(w-1)+pairs, v)
            exercise([w]+[h+2]*(w-1)+pairs, v)
            exercise([w]+[w+4*v]*(w-1)+pairs, v)
            exercise([w]+[h+1]*(w-1-3*v)+[h+2*v]*(3*v)+pairs, v)
    print('Alternating pair restorations', sum(events.values()), dict(events))


def targeted():
    events = Counter()
    def case(e, kind, high=0, b=0, top=0, gap=0, small=False):
        w = 512*e
        t = 3*w+e
        h = w+(e-high+2)//3
        m = w-high
        bound = (t-2)//2 if not small else w+2*e
        if kind == 'long':
            ordinary = [w]*m
        elif kind == 'ordinary':
            ordinary = [w]*(w//5)+[w+e]*(m-w//5)
        elif kind == 'swaps':
            ordinary = [w]*(w//5)+[h]*(w-3*(w//5)-16)+[h+1]*(2*(w//5)+16)
        elif kind == 'direct':
            ordinary = [w]+[h+1]*(m-1)
        else:
            n = gap*w//100
            ordinary = [w] + [h-1]*n + [h]*(m-1-n-top) + [h+1]*top
        pairs = [(154*w)//100]*b
        if b == 1:
            pairs = [2*w]
        singles = [t-1]*(e-2*b)
        ds = ordinary + [bound]*high + pairs + singles
        before = events[kind]
        test(ds, w, b, events, True)
        assert events[kind] == before+1, (kind, events)

    case(5, 'ordinary')
    case(6, 'long', high=6, b=1)
    case(7, 'weak', top=30)
    case(5, 'weak', top=1)
    case(6, 'direct')
    case(6, 'swaps')
    case(6, 'bonus', top=20)
    case(6, 'bonus', b=1, gap=12)
    case(6, 'bonus', b=2, gap=2)
    case(6, 'bonus', b=3, gap=3)
    case(7, 'bonus', high=1, top=24)
    case(9, 'bonus', high=3, b=1, gap=10)
    case(5, 'single chain', gap=25)
    case(5, 'chain', b=1, gap=35)
    case(6, 'chain', high=1, small=True)
    case(10, 'double', b=3)
    case(10, 'single', high=3)
    w = 11305
    pairs = [132*w//85]*11
    assert charge(w, pairs) == F(1, 4)
    test([w]+[w+7]*(w-1-w//10)+[w+8]*(w//10)+pairs, w, 11, events, True)
    print("Full restorations", 18, dict(events))


def sample(trials):
    rng = Random(3512)
    events = Counter()
    for trial in range(trials):
        e = rng.randint(5, 24)
        p = rng.choice([0, 0, rng.randint(-((e-5)//3), e)])
        scale = e+max(p, 0)
        w = 512*scale + rng.randrange(3)
        a = w-p
        t = 3*w+e
        d = rng.randrange(e)
        h = w+(e-d+2)//3
        b = rng.randrange((e+3*p)//2+1)
        pairs = sorted(rng.randint((t+b)//2, 31*w//20) for _ in range(b))
        singles = [t-1]*(e+3*p-2*b)
        high = [rng.randint(w+2*scale, (t-2)//2) for _ in range(d)]
        high.sort()
        # Use the largest possible population with the minimum deadline.
        big = h+rng.randint(1, e)
        mid = rng.randint(h, big)
        suffix = high+pairs+singles
        count = rng.randrange(w//2)
        base = density(suffix)+F(count, mid)+F(a-d-count, big)
        n = min(a-d-count, (1-base)//(F(1,w)-F(1,big)))
        if n < 1:
            continue
        ds = [w]*n+[mid]*count+[big]*(a-d-count-n)+suffix
        test(ds, a, b, events)
        events['a<W' if p > 0 else 'a=W' if not p else 'a>W'] += 1
        events['mixed'] += 1
    print("Seeded calendars", dict(events))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--trials', type=int, default=128)
    args = parser.parse_args()
    if not __debug__ or args.trials < 0:
        parser.error('enable assertions and use a nonnegative trial count')
    targeted()
    check_alternating()
    sample(args.trials)
