#!/usr/bin/env python3
"""Exact replays for the positive missing-row floor with one short task."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from check_hall_equal_donors import Calendar, need
from check_hall_minimum_step import check as check_step, tighten
from check_hall_penultimate import verify_word


def initialize(ds, visits):
    """Use direct initialization, also checking the anchor version separately."""
    a, D = ds[0], 2*ds[0]
    assert a >= 5 and len(ds) > D and min(ds[1:]) == D
    assert sum(Fraction(1, d) for d in ds) <= 1
    assert need(visits[0]) == a+1
    check_step(ds, visits)
    x, y, h = visits[0]
    rows = [set(row) for row in visits]
    rows[0].remove(h)
    if (x, y) == (a+1, D+2):
        owner, = [i for i, row in enumerate(rows) if a in row]
        rows[owner] ^= {a, a+1}
        rows[0] ^= {a, a+1}
    else:
        out, _, _ = tighten(ds, visits)
        assert rows == [set(row)-{None} for row in out]
    return rows


def repair(ds, visits, stats):
    a, D, k = ds[0], 2*ds[0], len(ds)+1-2*ds[0]
    start = initialize(ds, visits)
    cal = Calendar(a, 1, start, stats, ds)
    rows = cal.rows
    x, y = sorted(rows[0])
    h = cal.h
    delta = int(y > D)
    missing = {i for i in cal.high if min(rows[i]) > D}
    assert len(missing) == k-delta and h > D
    R = set(cal.high)-missing
    assert all(sorted(rows[i])[1] > D for i in R)
    assert sum(ds[i] < h for i in missing) <= 2-delta

    def mid(i):
        return min(v for v in rows[i] if v > D)

    donors = [i for i in sorted(R) if cal.fits(min(rows[i]))]
    helper = None
    if delta and x == a:
        helper = min((i for i in sorted(R) if ds[i] >= y), key=mid)
        high = sorted((i for i in donors if i != helper and min(rows[i]) >= h-D),
                      key=mid)
        u, J = high[:2]
        if mid(J) < h:
            cal.exchange(mid(u), h)
            stats['high pull'] += 1
    else:
        J = next((i for i in donors if mid(i) > h), None)
        if J is None:
            J = max(donors, key=mid)
            assert mid(J)-D >= 2+delta
            stats['early donor'] += 1
        if delta:
            helper = next(i for i in sorted(R) if i != J and ds[i] >= y)

    cal.take(min(rows[J]))
    if helper is not None:
        cal.exchange(min(rows[helper]), y)
        missing.add(helper)
        R.remove(helper)
    assert len(R) == D-2 and len(missing) == k
    for v in (1, 2, 3):
        if v not in rows[0]:
            cal.exchange(max(rows[0]), v)
    assert rows[0] == {1, 2, 3}

    # Shorten the interval. No step moves a date on the deficient donor.
    while True:
        for i in sorted(set(cal.high)-{J}):
            part = [v for v in rows[i] if D < v < cal.h]
            if len(part) >= 2 or (part and i in missing and ds[i] >= cal.h):
                stats['repeat' if len(part) >= 2 else 'loose'] += 1
                cal.exchange(max(part), cal.h)
                break
        else:
            break

    q = cal.h-D
    early = [cal.owner(v) for v in range(D+1, cal.h)]
    assert len(set(early)) == len(early)
    p = len(missing.intersection(early))
    assert p <= 2
    if J in early:
        assert p <= 1 and mid(J)-D >= p+2
    c = 1+max(b for b in range(q)
              if sum(ds[i] <= D+b for i in missing) == b)
    assert c <= 3
    eligible = [i for i in sorted(R) if ds[i] >= D+c]
    assert eligible
    direct = next((i for i in eligible if mid(i) <= ds[i]), None)
    if p <= 1:
        reason = 'at most one'
    elif any(i not in early for i in eligible):
        reason = 'outside'
    elif direct is not None:
        reason = 'direct'
    else:
        reason = 'matching only'

    if p == 2 and (c == 1 or (not delta and c == 2)):
        assert reason == 'outside'
    if p == 2 and (q <= 7 or a == 5):
        assert reason in ('outside', 'direct')

    while reason != 'direct' and cal.h > D+c:
        for v in range(D+c, cal.h):
            i = cal.owner(v)
            if i == J:
                continue
            bound = ds[i] + (min(rows[i]) if i in R else 0)
            if bound >= cal.h:
                stats['middle' if i in R else 'missing first'] += 1
                cal.exchange(v, cal.h)
                break
        else:
            raise AssertionError('blocked tail')
    assert cal.h == D+(q if reason == 'direct' else c)

    # Remove the largest allowed first-date lower bound.
    lower = {i: mid(i)-ds[i] for i in R}
    H = direct if reason == 'direct' else max(eligible, key=lower.get)
    order = sorted(R-{H}, key=lower.get)
    target = dict(enumerate(order, 4))
    assert all(lower[i] <= v for v, i in target.items())
    if H != J:
        cal.exchange(min(rows[H]), cal.h)
        while target[cal.h] != J:
            stats['prefix path'] += 1
            cal.exchange(min(rows[target[cal.h]]), cal.h)
    else:
        stats['direct donor'] += 1
    cal.take(cal.h)
    assert [step[0] for step in cal.trace if step[0] not in ('swap', 'hole')] == [
        'raise', 'finish']
    verify_word(start, ds, cal.trace)
    stats['runs'] += 1
    stats['delta='+str(delta)] += 1
    stats['c='+str(c)] += 1
    stats[reason] += 1
    return cal.trace


def obstruction():
    ds = (5, 10)+(11,)*7+(30, 33)
    visits = ((6, 10, 16),)+tuple((i, i+10, i+20) for i in (1,2,3,4,5,7,8,9))
    visits += ((20, 26, 30), (31, 32, 33))
    assert sum(Fraction(1, d) for d in ds) == 1
    assert max(ds[1:9]) == 11 and ds[1] == 10 and visits[1][1] == 11
    reserved = {row[1] for row in visits[1:9]}
    assert set(range(11, 16)) <= reserved
    choices = [row for row in combinations(range(1, 16), 3) if need(row) <= 5]
    assert len(choices) == 125
    assert not any(row[-1] > 10 and reserved.isdisjoint(row) for row in choices)
    trace = [('raise', 2), ('swap', 10, 1), ('swap', 6, 3),
             ('hole', 11, 16), ('finish', 11)]
    verify_word(initialize(ds, visits), ds, trace)
    stats = Counter()
    repair(ds, visits, stats)
    assert stats['middle'] > 0
    print('obstruction, legal short triples', len(choices), dict(stats))


def direct_case():
    # Both early missing rows are forced into offsets 1 and 2. Every
    # represented row outside the window has excess only 2.
    ds = (6, 12, 30, 30, 30)+(14,)*6+(13, 14)
    visits = ((5,12,19), (4,15,27), (1,16,29), (2,17,32), (3,18,33))
    visits += tuple((f, f+14, f+28) for f in range(6,12))
    visits += ((13,26,30), (14,28,31))
    stats = Counter()
    repair(ds, visits, stats)
    assert stats['direct'] == stats['c=3'] == 1
    print('direct release', dict(stats))


def density_bound():
    """Relax the deadlines separately for each possible pair of early offsets."""
    count = 0
    for D in range(10, 41, 2):
        for q in range(3, 8):
            for offsets in combinations(range(1, q), 2):
                for c in (1, 2, 3):
                    if not set(range(1, c)) <= set(offsets):
                        continue
                    # No direct release or eligible row outside the window.
                    caps = [u-1 for u in range(1, q) if u not in offsets]
                    caps += [c-1]*(D-2-len(caps))
                    caps[caps.index(min(caps))] = 0  # The minimum D is attained.
                    upper = sum(Fraction(e, D+e) for e in caps)
                    lower = sum(Fraction(D, D+(c-1 if u < c else q-1))
                                for u in offsets)
                    assert upper < lower
                    count += 1
    assert count == 880
    print('density projections', count)


def exceptional():
    # q=8 after cleanup at a=5. The new missing row takes offset 2.
    ds = (5,11,11,11,11,10,13,24,24,24,11)
    visits = ((6,12,18), (2,13,23), (3,14,24), (4,15,25), (5,16,26),
              (7,17,27), (8,19,29), (1,20,30), (9,22,32), (10,28,33), (11,21,31))
    stats = Counter()
    trace = repair(ds, visits, stats)
    assert stats['outside'] == stats['delta=1'] == stats['c=2'] == 1
    assert trace[-3:] == [('hole', 13, 18), ('hole', 12, 13), ('finish', 12)]
    print('exceptional', dict(stats))


def longer_window():
    # At q=8 neither shortcut is guaranteed. Test the actual assignment.
    ds = (7,14,17,18,19,20)+(16,)*9
    visits = ((6,14,22), (3,17,30), (1,18,35), (2,19,36), (4,20,37), (5,21,38))
    visits += tuple((f, f+16, f+32) for f in range(7,14))
    visits += ((15,31,33), (16,32,34))
    stats = Counter()
    trace = repair(ds, visits, stats)
    assert stats['matching only'] == stats['c=3'] == 1
    assert trace[4:6] == [('hole', 18, 22), ('hole', 17, 18)]
    print('longer window', dict(stats))


def build(a, k, special, blocked, reverse):
    """Two fixed orders, specified missing phases, other missing rows at the end."""
    D = 2*a
    T = 3*(D+k-1)
    _, y, _ = special
    prefix = sorted(set(range(1, D+1))-set(special), reverse=reverse)
    tail = set(range(D+1, T+1))-set(special)
    missing = [(D+u, 2*D+u, 3*D+u) for u in blocked]
    for row in missing:
        tail.difference_update(row)
    for _ in range(k-int(y>D)-len(blocked)):
        row = tuple(sorted(tail)[-3:])
        tail.difference_update(row)
        missing.append(row)
    slots = sorted(tail)
    r = len(prefix)
    assert len(slots) == 2*r
    reps = [(f, slots[j], slots[r+j]) for j, f in enumerate(prefix)]
    tight = next((i for i, row in enumerate(reps) if need(row) <= D), None)
    if tight is None:
        return None
    caps = [row[0] if j < len(blocked) else 4*T for j, row in enumerate(missing)]
    for slack in range(1, D+1):
        ds = (a,)+tuple(D if j == tight else max(D+slack, need(row))
                        for j, row in enumerate(reps))+tuple(caps)
        if sum(Fraction(1, d) for d in ds) <= 1:
            return ds, (special, *reps, *missing)
    return None


def projected(a, k, expected):
    stats = Counter()
    D = 2*a
    triples = set()
    for x, g, z in product(range(1, a+2), repeat=3):
        y, h = x+g, x+g+z
        if max(x,g,z) != a+1 or h <= D:
            continue
        special = (x,y,h)
        triples.add(special)
        possible = [u for u in range(1, min(h-D, 3*k-2)) if D+u != y]
        for size in range(3-int(y>D)):
            for blocked in combinations(possible, size):
                for reverse in (False, True):
                    case = build(a,k,special,blocked,reverse)
                    if case is None:
                        stats['skipped'] += 1
                    else:
                        repair(*case, stats)
    assert stats['matching only'] == 0
    assert (len(triples), stats['runs'], stats['skipped'], stats['middle']) == expected
    print('projection', a, k, 'relaxed triples', len(triples), dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    obstruction()
    direct_case()
    density_bound()
    exceptional()
    longer_window()
    projected(5, 2, (73, 380, 138, 288))
    projected(6, 3, (97, 705, 371, 572))
