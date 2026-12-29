#!/usr/bin/env python3
"""Replay the path construction with two adjacent triple deadlines and late pairs."""

import argparse
from collections import Counter
from fractions import Fraction
from random import Random

from check_second_visit_exchange import audit, core, restore


def capacity(w, g, s, k, d, losses):
    r = s+k-1-(d == 1)
    assert 0 < r < w
    return sum(Fraction(u, 2*w-u) for u in losses) <= Fraction(3*g*(w-r), 5*w+r)


def paths(w, e, d, late, s, losses, events):
    """Guard lists of (step, column). Return the number of positive steps too."""
    g = s-late-d
    m = (len(losses)-g)//2
    assert len(losses) == g+2*m
    a = [0]+losses[g::2]
    k = sum(t > 0 for t in a)
    lists = [[] for _ in range(g)]
    if not k:
        events['zero'] += 1
        return lists, k
    assert g > 0
    scale = (w-e-g)//2
    assert scale >= k
    x = max(s, scale+d+late)
    assert x <= w-scale-1 and 2*(x+scale) <= 2*w-g+4+2*late
    if k <= g:
        events['one'] += 1
        for i in range(1, k+1):
            lists[i-1].append((i, x+i))
        return lists, k
    if not capacity(w, g, s, k, d, losses):
        events['batches'] += 1
        events[f'{(k+g-1)//g} batches'] += 1
        assert k <= 3*g and 2*(w-e-g) <= 3*(k+g)+late+1
        z = x
        for i in range(1, k+1):
            j, c = divmod(i-1, g)
            if j and not c:
                z += max(0, a[i]-g)
            assert 2*(z+j*g+scale) <= 2*w-g+4+2*late and z <= w-scale-1
            lists[c].append((i, z+i))
        return lists, k

    events['charging'] += 1
    r = s+k-1-(d == 1)
    i = 1
    used = set()
    for j in range(g):
        if i > k:
            break
        budget = w-r-losses[j]
        start = i
        while i <= k and a[i] <= budget:
            budget -= a[i]
            i += 1
        if i <= start+1:
            p = x+j+1
            lists[j].append((start, p))
            used.add(p)
            i = start+1
        else:
            lists[j] = [(v, 0) for v in range(start, i)]
    assert i == k+1
    for path in lists:
        if len(path) < 2:
            continue
        p = s
        for index, (i, _) in enumerate(path):
            p += a[i]
            while p in used:
                p += 1
                events['skips'] += 1
            used.add(p)
            path[index] = (i, p)
    return lists, k


def cut(w, e, pairs, positive):
    """Largest late block, with two count caps."""
    b = len(pairs)
    limit = min((b-positive)//2, (e-3)//2)
    late = limit
    for j in range(limit):
        late = min(late, j+max(0, pairs[-1-j]-2*w-2))
    return late


def parameters(w, r, b):
    e, v, a = 2*b-3*r, 2*r-b, w-r
    return (w >= 18 and 1 <= r < w-1 and 3 <= e < w and b < min(3*a, 3*e)
            and b <= 3*r and (b < 3*(e-1) or 6*v+4 > w-1))


def construct(w, r, h, pairs, events):
    b = len(pairs)
    a, e, v = w-r, 2*b-3*r, 2*r-b
    assert parameters(w, r, b) and 0 < h < a and pairs == sorted(pairs)
    assert all(3*w+e+i <= 2*t and 3*t <= 6*w+2*e-2 for i, t in enumerate(pairs))
    u = [max(0, 2*w-t) for t in pairs]
    positive = sum(t > 0 for t in u)
    late = cut(w, e, pairs, positive)
    assert 2*late <= b-positive and 2*late+3 <= e
    assert all(x >= 2*w+2+i for i, x in enumerate(pairs[b-late:], 1))
    if 2*late+5 > e:
        events['horizon cap'] += 1
    elif 2*late+2 > b-positive:
        events['count cap'] += 1
    else:
        assert any(x <= 2*w+2+i for i, x in enumerate(pairs[b-late-1:]))
        events['deadline cut'] += 1

    end = b-2*late
    assert end >= 2
    d = 2 if h >= u[end-2]+2 else 1
    t = v+late+d
    s, g, m = 3*t, 3*v+2*late+2*d, e-2*late-2*d+1
    assert g >= 0 and 0 <= m and s+m < w and s >= d+late
    assert end == g+2*m+2*d-2
    events['shift '+str(d)] += 1
    if late:
        events['late'] += 1
    slots = [None]*b
    for i in range(1, late+1):
        slots[end+i-1] = (w+d+i, 3*w+d+i)
        slots[b-late+i-1] = (2*w+d+i, 3*w+e-late+i)

    ordinary = [(3*i+1, 3*i+2, 3*i+3) for i in range(t)]
    y = w+1
    offset = 0
    if d == 1:
        paid = [(w+1, 2*w+1, 3*w+1)]
    else:
        paid = [(w, 2*w+1, 3*w+1), (w+1, 2*w+2, 3*w+2)]
        offset = 2 if g == 0 or (g == 1 and u[0]+2 <= h) else 0
        j = 0 if offset else end-2
        y = w-u[j] if g else max(w-h+2, e-late+u[0])
        assert s+m < y <= w-u[j] and w-y+2 <= h
        slots[j] = (w+y, 3*w+e-late)
        slots[j+1] = (w+2, 2*w+y)

    losses = u[offset:offset+g+2*m]
    single_path = d == 2 and g <= 1
    if single_path:
        events[f'single path {g}'] += 1
        if not offset:
            events['small shift'] += 1
        key = s if g else y
        path = []
        for i, loss in enumerate(losses[g::2], 1):
            if not loss:
                break
            p = key+loss
            path.append((i, p))
            key = p+(p >= y)
        lists, k = [path], len(path)
        if not g and k:
            events['high key'] += 1
    else:
        lists, k = paths(w, e, d, late, s, losses, events)

    used, tails = set(), []
    free = iter(range(s+1, y))
    for j in range(len(lists)+m-k):
        if j < len(lists):
            key = y if single_path and not g else d+late+j+1
            path = lists[j]
        else:
            key = next(p for p in free if p not in used)
            path = [(k+1+j-len(lists), key)]
        for i, p in path:
            assert p not in used and s < p <= w-(d == 2)
            assert p < y or single_path
            used.add(p)
            z = p+(p >= y)
            rank = offset+g+2*i-2
            assert p >= key+u[rank] and z <= w-u[rank+1]
            slots[rank] = (p, 2*w+key)
            tails.append((key, rank+1, w+z))
            key = z
        if j < g:
            slots[offset+j] = (w+late+d+1+j, 2*w+key)
        elif single_path and not g and not j:
            slots[1] = (w+2, 2*w+key)

    assert len(used) == len(tails) == m
    for i, (key, rank, start) in enumerate(sorted(tails), 1):
        assert key >= d+late+i
        slots[rank] = (start, 3*w+d+late+i)
    for p in range(s+1, w+1-(d == 2)):
        if p in used:
            continue
        if p >= y:
            paid.append((p, w+p+1, 2*w+p+1))
        else:
            ordinary.append((p, w+p, 2*w+p))
    assert len(paid)+len(ordinary) == a and len(paid) <= h
    return ordinary+paid+slots


def replay(w, r, h, pairs, events, stride):
    ds = [w]*(w-r-h)+[w+1]*h+pairs
    budget = Fraction(r, w)+Fraction(h, w*(w+1))
    assert sum(Fraction(1, x) for x in pairs) <= budget
    try:
        rows = construct(w, r, h, pairs, events)
        counts = [3]*(w-r)+[2]*len(pairs)
        audit(rows, ds, counts)
        if events['calendars'] % stride == 0:
            actual, tail = core(ds)
            assert actual == counts
            restore(ds, rows, tail, Counter())
            events['restored'] += 1
        events['calendars'] += 1
    except Exception:
        print('failed', w, r, h, pairs)
        raise


def grid(limit, events, stride):
    for w in range(18, limit+1):
        for r in range(1, (2*w+1)//3):
            for b in range(3*r//2+1, min(3*r, (w+3*r-1)//2)+1):
                if not parameters(w, r, b):
                    continue
                t = 3*(w-r)+2*b
                cap = (2*t-2)//3
                if 2*cap < t+b-1:
                    continue
                for value in range((t+b)//2, cap+1):
                    h = 1+((w*b-r*value)*(w+1)-1)//value
                    if h >= w-r:
                        continue
                    for height in sorted({max(h, 1), w-r-1}):
                        replay(w, r, height, [value]*b, events, stride)


def sample(trials, events, stride):
    rng = Random(8137)
    for i in range(trials):
        w = rng.randint(18, 220)
        r = rng.randint(1, (2*w-1)//3)
        a = w-r
        b = rng.choice([2*r+rng.randint(-2, 3), rng.randint(3*r//2+1, 3*r)])
        if not parameters(w, r, b):
            continue
        h = rng.choice([1, a-1, a-1, rng.randint(1, a-1)])
        t = 3*a+2*b
        cap = (2*t-2)//3
        if 2*cap < t+b-1:
            continue
        budget = r/w+h/(w*(w+1))
        if b/cap > budget+1e-11:
            continue
        if i%3 == 0:
            cap = rng.randint(max((t+b)//2, int(b/budget+1-1e-9)), cap)
        pairs = []
        left = budget
        while len(pairs) < b:
            count = b-len(pairs)
            size = rng.choice([1, count, rng.randint(1, count)])
            minimum = max((t+len(pairs)+size)//2, pairs[-1] if pairs else 0,
                          int(size/(left-(count-size)/cap)+1-1e-8))
            if minimum > cap:
                break
            x = rng.choice([minimum, minimum, rng.randint(minimum, cap)])
            pairs.extend([x]*size)
            left -= size/x
        if len(pairs) == b and sum(Fraction(1, v) for v in pairs) <= Fraction(
                r*(w+1)+h, w*(w+1)):
            replay(w, r, h, pairs, events, stride)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=29)
    parser.add_argument('--trials', type=int, default=2000)
    parser.add_argument('--stride', type=int, default=200)
    args = parser.parse_args()
    # A crossing at offset 3 needs its neighbour at offset 2. Also
    # exercise both single-path variants and all batch counts directly.
    cases = [
        (18, 2, 15, [39]*6),
        (70, 20, 49, [135]*4+[143]*38),
        (70, 20, 24, [116]+[142]*40),
        (330, 14, 315, [528]+[645]*28),
        (80, 32, 47, [139]*15+[v for v in range(140, 160) for _ in range(2)]+[163]*5),
        (55, 20, 34, [102]*22+[v for v in range(103, 110) for _ in range(2)]+[112]*3),
        (72, 29, 1, [125]*16+[v for v in range(126, 144) for _ in range(2)]+[146]),
    ]
    events = Counter()
    for case in cases:
        replay(*case, events, 1)
    assert events['high key'] == events['small shift'] == events['3 batches'] == 1
    assert events['2 batches'] == 2
    print('regressions', dict(sorted(events.items())), flush=True)
    for name, job, amount in [('grid', grid, args.limit), ('seeded', sample, args.trials)]:
        events = Counter()
        job(amount, events, args.stride)
        print(name, dict(sorted(events.items())), flush=True)


if __name__ == '__main__':
    main()
