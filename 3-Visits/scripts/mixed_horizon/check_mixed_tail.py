#!/usr/bin/env python3
"""Construct both mixed calendars in mixed_tail.md and audit the physical days."""

import argparse
from collections import Counter
from random import Random

from check_extra_horizon import crossing, flexible
from check_mixed_horizon import density
from check_second_visit_exchange import audit, core, restore


def shifted(w, a, b, c, e, h):
    p = w-a
    r = e-h
    assert 0 <= c < e and 0 < r and b >= 3*r and 2*(b-2*r) <= w-h
    s, v = b-p-r, b-3*r
    assert s >= 0 and 3*s+c == v+e
    triples = [(3*i+1, 3*i+2, 3*i+3) for i in range(s)]
    pairs = [(w+e+i, 2*w+e+i) for i in range(1, v+1)]
    last = []
    used = set()
    for i in range(1, r+1):
        lo, hi = (w+h)//2+i, w+h+i
        used.update((lo, hi))
        pairs.extend(((lo, w+hi), (hi, 2*w+lo)))
        last.append((w+lo, 2*w+hi))
    triples.extend((i, w+i, 2*w+i) for i in range(v+e+1, w+h+1) if i not in used)
    return triples+pairs+last+[(3*s+i,) for i in range(1, c+1)]


def few(w, a, b, c, e):
    p = w-a
    assert 0 <= c < e and b >= 3*e and 2*(b-2*e) > w
    free = [1+(j*w)//p for j in range(3*p)]
    cols = set(free[:p])
    rows = [(x, w+x, 2*w+x) for x in range(1, w+1) if x not in cols]
    free.extend(range(3*w+1, 3*w+e+1))
    u = (e+c+1)//2
    rows.extend((free[2*i], free[2*i+1]) for i in range(u))
    rows.extend((free[u+i], free[b+c+i]) for i in range(u, b))
    rows.extend((x,) for x in free[b+u:b+u+c])
    return rows


def variable_cut(w, e, fast, pairs, singles, events):
    t, a, b, c = 3*w+e, len(fast), len(pairs), len(singles)
    assert w-a >= 12*e and b < 2*e and c >= e
    ds = fast + pairs + singles
    assert density(ds) <= 1
    assert any(d < w+i for i, d in enumerate(fast[-e:], 1))
    assert sum(3*d <= 8*w for d in singles) < 24*e
    rows = [()] * len(ds)
    date = t+1
    for i in range(len(ds)-1, len(ds)-1-e, -1):
        date = min(date-1, ds[i])
        rows[i] = (date,)
    f = date-1
    length = 3*w-f
    assert 1 <= length <= min(a, (w-e)//2)
    if length > w//16:
        events['deep cut'] += 1

    marks = {r[0] for r in rows if r}
    dates = [x for x in range(f+1, t+1) if x not in marks]
    jobs = sorted((h*d, i, h) for i, d in enumerate(fast+pairs)
                  for h in range(1, 4 if i < a else 3))
    groups = {2: [], 3: []}
    for date, (due, i, k) in zip(dates, jobs[-length:], strict=True):
        assert k >= 2 and date <= due
        if not rows[i]:
            groups[k].append(i)
        rows[i] += (date,)

    g = sum(i < a for i in groups[2])
    assert g < e and len(groups[2]) < 3*e
    events['G2 triple'] += int(g > 0)
    events['G2 pair'] += int(len(groups[2]) > g)
    events['G3'] += int(bool(groups[3]))
    for k, group in groups.items():
        x = (w if k == 3 else f//2+1) - len(group)
        for i in group:
            d, match = ds[i], rows[i][0]
            v = min(d, (t+k-1)//k)
            x = max(x+1, match-(k-1)*v)
            assert x <= d
            if k == 3:
                events['G3 overflow'] += int(x+v > 2*w or x > w)
                rows[i] = (x, x+v, match)
            else:
                rows[i] = (x,) + rows[i]

    day = 1
    for i in range(a, a+b):
        if not rows[i]:
            rows[i] = (day, day+1)
            day += 2
    used = {x for row in rows for x in row}
    cols = iter(x for x in range(w-length, 0, -1)
                if all(x+j*w not in used for j in range(3)))
    for i in range(a):
        if not rows[i]:
            x = next(cols)
            rows[i] = (x, w+x, 2*w+x)
    used = {x for row in rows for x in row}
    dates = [x for x in range(1, t+1) if x not in used]
    assert len(dates) == c-e and all(3*x <= 8*w for x in dates)
    rows[a+b:a+b+c-e] = [(x,) for x in dates]
    return rows


def construct(w, e, fast, pairs, singles, events):
    """The deadline lists are individually sorted. Check (1) and all visits."""
    a, b, c = len(fast), len(pairs), len(singles)
    t = 3*w+e
    assert e >= 1 and 3*a+2*b+c == t
    assert all(w <= d and 2*d <= t-2 for d in fast)
    assert all(t+i-1 <= 2*d and 3*d <= 2*t-2 for i, d in enumerate(pairs, 1))
    assert all(2*(t+i)-1 <= 3*d and d < t for i, d in enumerate(singles, 1))
    if c < e:
        if 2*(b-2*e) <= w:
            rows = shifted(w, a, b, c, e, 0)
            events['shifted'] += 1
        else:
            rows = few(w, a, b, c, e)
            events['even'] += 1
    else:
        assert w-a >= 12*e
        if b >= 2*e:
            rows = sum(crossing(w, a, b, e, 0, events), [])
        elif all(d >= w+i for i, d in enumerate(fast[-e:], 1)):
            rows = sum(flexible(w, a, b, e, events), [])
        else:
            rows = variable_cut(w, e, fast, pairs, singles, events)
            events['variable cut'] += 1
    audit(rows, fast+pairs+singles, [3]*a+[2]*b+[1]*c)
    return rows


def grid(width, events):
    # Every allowed choice of counts at these widths for the few-singles rule.
    for w in range(1, width+1):
        for p in range(1, w):
            for e in range(1, 3*p//5+1):
                t = 3*w+e
                for c in range((3*p+e) % 2, e, 2):
                    b = (3*p+e-c)//2
                    if 3*((t+b)//2) > 2*t-2:
                        continue
                    pairs = [(t+i)//2 for i in range(1, b+1)]
                    singles = [(2*(t+i)+1)//3 for i in range(1, c+1)]
                    if b >= 3*e:
                        construct(w, e, [w]*(w-p), pairs, singles, events)
                    elif b >= 3:
                        r, a = b//3, w-p
                        h = e-r
                        if h >= a or 2*(b-2*r) > w-h or 2*(w+h) > t-2:
                            continue
                        fast = [w]*(a-h)+list(range(w+1, w+h+1))
                        rows = shifted(w, a, b, c, e, h)
                        audit(rows, fast+pairs+singles, [3]*a+[2]*b+[1]*c)
                        events['assisted'] += 1


def profiles(trials, rng):
    for j in range(trials):
        e = rng.randint(2, 10)
        w = rng.randint(28*e, 125*e)
        p = rng.randint(12*e, (w-4*e)//2)
        a, t = w-p, 3*w+e
        b = rng.randrange(2*e) if j % 13 else rng.randint(2*e, p)
        c = 3*p+e-2*b
        y = rng.randrange(e)
        g = e-1-y
        if j % 17 == 0:
            y, g = e, 0
        fast = [w]+[w+y]*(a-g-1)
        fast += sorted(rng.randint(w+y, (t-2)//2) for _ in range(g))
        pairs = [max((t+i)//2, rng.randint((t+1)//2, (2*t-2)//3))
                 for i in range(1, b+1)]
        depth = rng.randint(1, max(1, w*e//c))
        singles = [max((2*(t+i)+1)//3, t-rng.randint(depth, 2*depth))
                   for i in range(1, c+1)]
        if j % 2:
            singles[:e] = [t-1]*e
        if j % 3 == 0:
            singles[-e:] = [(2*(t+i)+1)//3 for i in range(1, e+1)]
        yield w, e, fast, sorted(pairs), sorted(singles)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--width', type=int, default=36)
    parser.add_argument('--trials', type=int, default=200)
    parser.add_argument('--stride', type=int, default=1000)
    args = parser.parse_args()
    if not __debug__ or args.stride <= 0:
        parser.error("use assertions and a positive stride")
    events = Counter()
    grid(args.width, events)
    # First case puts both of a triple's returns in the matched suffix.
    for fast, limit in (([384]+[386]*282+[579]*5, 1150),
                        ([384]+[391]*287, 1125)):
        construct(384, 8, fast, [], [limit]*296, events)
    assert events['G2 triple'] and events['deep cut']
    for w, e, fast, pairs, singles in (
            (56, 2, [56]+[57]*31, [], [169]*74),
            (48, 3, [48]*33, [90]*24, [])):
        ds = fast+pairs+singles
        assert density(ds) <= 1
        rows = construct(w, e, fast, pairs, singles, events)
        counts, tail = core(ds)
        assert counts == list(map(len, rows))
        restore(ds, rows, tail, Counter())
    checked = restored = 0
    for w, e, fast, pairs, singles in profiles(args.trials, Random(187)):
        ds = fast+pairs+singles
        if density(ds) > 1:
            continue
        rows = construct(w, e, fast, pairs, singles, events)
        if w <= 125 and checked % args.stride == 0:
            counts, tail = core(ds)
            if counts == list(map(len, rows)):
                restore(ds, rows, tail, Counter())
                restored += 1
        checked += 1
    print(f'density-eligible samples {checked}/{args.trials}, restored {restored} plus 2 examples')
    print(dict(sorted(events.items())))


if __name__ == '__main__':
    main()
