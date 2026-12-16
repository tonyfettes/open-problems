#!/usr/bin/env python3
"""Audit the greedy prefix bound, mixed interval matching and full restoration."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

from check_second_visit_exchange import audit, core, restore


def density(ds):
    return sum((Fraction(1, d) for d in ds), Fraction())


def reservations(ds):
    # Bit t-1 represents day t.
    used = 0
    qs, ms = [], []
    for d in ds:
        q = (((1 << d) - 1) & ~used).bit_length()
        assert q
        used |= 1 << (q - 1)
        m = (((1 << (q + d)) - 1) & ~used).bit_length()
        assert m > d
        used |= 1 << (m - 1)
        qs.append(q)
        ms.append(m)
    return qs, ms


def check_prefix(ds, counts):
    r = density(ds)
    assert 5*r <= 2
    qs, ms = reservations(ds)
    for k, (d, q, m) in enumerate(zip(ds, qs, ms)):
        assert q >= d-k and 2*m >= 4*d-3*k and 5*m > 7*d
    due = sorted([*ds, *ms, *(m+d for m, d in zip(ms, ds))])
    assert all(7*i < 3*t for i, t in enumerate(due, 1))
    if 3*r <= 1:
        assert all(i*r.denominator <= t*r.numerator for i, t in enumerate(due, 1))
        counts["proportional"] += 1
    # Doubling, simultaneously at every integer v >= the largest deadline.
    for q, m in zip(sorted(qs), sorted(ms)):
        assert 2*q <= max(ds[-1], m)
    # (4) only needs testing when a new second date enters.
    z = 0
    for i, (t, d) in enumerate(sorted(zip(ms, ds)), 1):
        z = max(z, d)
        part = [e for e in ds if e <= z]
        assert 2*t*density(part) - 3*len(part) >= Fraction(2*i, 3)
        if 2*t < 3*z:
            counts["negative term in (4)"] += 1
    counts["quota profiles"] += 1


def sharpness(k):
    s, length, b = k*k, 3*k**3, k**3+k*k
    ds = [length-s]*s + [length]*b
    _, ms = reservations(ds)
    t = 3*(length-s)
    load = sum((d <= t) + (m <= t) + (m+d <= t) for d, m in zip(ds, ms))
    assert load-t*density(ds) == k


def interval_obstruction():
    ds = (6, 9, 9, 9)
    tested = 0
    for u in range(1, 13):
        for others in combinations(range(1, 19), 3):
            if u in others:
                continue
            tested += 1
            ms = (u, *others)
            due = sorted([*ds, *ms, *(d+m for d, m in zip(ds, ms))])
            if any(v < 2*i-1 for i, v in enumerate(due, 1)):
                continue
            assert any(2*sum((s < m <= v) + (s < m-d and d <= v)
                             for d, m in zip(ds, ms)) > v-s+1
                       for v in range(2, 19) for s in range(1, v))
    assert tested == 8160
    ms, qs = (10, 12, 14, 18), (4, 3, 5, 9)
    assert len(set(ms+qs)) == 8
    assert all(m-d <= q <= d for m, d, q in zip(ms, ds, qs))
    due = sorted([*ds, *ms, *(d+m for d, m in zip(ds, ms))])
    assert all(v >= 2*i for i, v in enumerate(due, 1))


def extend(triples, b, c):
    """Keep any compact schedule of a triples when b+c >= 3a."""
    a = len(triples)
    t = 3*a + 2*b + c
    assert b+c >= 3*a
    v = (t-b)//2
    pairs = [(v+i, t-b+i) for i in range(1, b+1)]
    singles = [(j,) for j in range(3*a+1, t-b+1) if not v < j <= v+b]
    return triples + pairs + singles


def check_counts(limit, counts):
    for a in range(1, limit+1):
        triples = [(j, a+j, 2*a+j) for j in range(1, a+1)]
        for b in range(1, 3*a+2):
            for c in range(max(0, 3*a-b), 3*a-1):
                t = 3*a + 2*b + c
                if 3*b >= t:
                    continue
                ds = ([a]*a + [(t+i)//2 for i in range(1, b+1)] +
                      [(2*(t+i)+1)//3 for i in range(1, c+1)])
                audit(extend(triples, b, c), ds, [3]*a+[2]*b+[1]*c)
                counts["count reductions"] += 1


def construct(ds, demands, counts):
    a, b, c = map(demands.count, (3, 2, 1))
    t = 3*a + 2*b + c
    assert demands == [3]*a + [2]*b + [1]*c + [0]*(len(ds)-a-b-c)
    if not t:
        return [()]*len(ds)
    assert 5*density(ds[:a]) <= 2 and 2*ds[a-1] <= t-2
    if b+c >= 3*a:
        triples = match(ds[:a], a, 0, 0, counts)
        return extend(triples, b, c) + [()]*(len(ds)-a-b-c)
    return match(ds, a, b, c, counts)


def match(ds, a, b, c, counts):
    t = 3*a + 2*b + c
    qs, ms = reservations(ds[:a])
    jobs = []  # right, left, label
    for k, (d, m) in enumerate(zip(ds, ms)):
        jobs += [(d, m-d, k), (m, m, k), (m+d, 1, k)]
    if b:
        jumps = Counter(hi for hi, _, _ in jobs)
        jumps.update(ds[a+b:a+b+c])
        w = [0]*(b+1)
        load = 0
        for day in range(t):
            load += jumps[day]
            first = max(1, day-load-b+1)
            if first <= b:
                w[first] = day+1
        for i, d in enumerate(ds[a:a+b], 1):
            assert 2*d >= t+i-1 and 3*d <= 2*t-2
            w[i] = max(w[i], w[i-1])
            assert 1 <= w[i] <= t-b+i <= 2*d
            if w[i] > d+1:
                counts["pair lower bound active"] += 1
            jobs += [(d, max(1, w[i]-d), a+i-1), (w[i], 1, a+i-1)]
    for i, d in enumerate(ds[a+b:a+b+c], 1):
        assert d < t and 3*d >= 2*(t+i)-1
        jobs.append((d, 1, a+b+i-1))
    used = 0
    rows = [[] for _ in ds]
    for hi, lo, k in sorted(jobs):
        spot = (used + (1 << (lo-1))) & ~used
        day = spot.bit_length()
        assert lo <= day <= hi
        rows[k].append(day)
        used |= spot
    dates = {v: i for i, v in enumerate(sorted(v for row in rows for v in row), 1)}
    for i, row in enumerate(rows):
        d = ds[i]
        row.sort()
        assert all(0 < y-x <= d for x, y in zip([0]+row, row))
        if i < a:
            counts["reassigned first"] += qs[i] not in row
        rows[i] = tuple(dates[v] for v in row)
    return rows


def replay(ds, counts):
    demands, tail = core(ds)
    rows = construct(ds, demands, counts)
    audit(rows, ds, demands)
    restore(ds, rows, tail, counts)
    counts["full restorations"] += 1


def random_profiles(rng, trials, counts):
    for _ in range(trials):
        a = rng.randint(1, 36)
        c = rng.randint(0, 3*a-2)
        low = max(0, (2*((5*a+1)//2) + 2 - 3*a - c + 1)//2)
        if low > 3*a+c-1:
            continue
        b = rng.randint(low, 3*a+c-1)
        t = 3*a+2*b+c
        if 3*((t+b)//2) > 2*t-2:
            continue
        upper = (t-2)//2
        lo = rng.randint(max(3, 4*a-upper), (5*a+1)//2)
        ds = sorted(rng.randint(lo, upper) for _ in range(a))
        if 5*density(ds) > 2:
            continue
        check_prefix(ds, counts)
        # Randomly interleave the first omitted bounds. Even if deadlines
        # change their order, the assigned lower bounds imply the joint ranks.
        max_b = (2*t-2)//3
        ranks = set(rng.sample(range(1, min(2*max_b+1-t, b+c)+1), b))
        pairs, singles = [], []
        for j in range(1, b+c+1):
            if j in ranks:
                lower = (t+j)//2
                pairs.append(lower if j % 2 else rng.randint(lower, max_b))
            else:
                lower = (2*(t+j)+1)//3
                singles.append(lower if j % 2 else rng.randint(lower, t-1))
        omitted = sorted([2*d+1 for d in pairs] + [(3*d+1)//2 for d in singles])
        assert all(v >= t+j for j, v in enumerate(omitted, 1))
        ds.extend(sorted(pairs))
        ds.extend(sorted(singles))
        if density(ds) > 1:
            counts["mixed above unit density"] += 1
        demands = [3]*a+[2]*b+[1]*c
        rows = construct(ds, demands, counts)
        audit(rows, ds, demands)
        counts["mixed profiles"] += 1
        if counts["mixed profiles"] % 20 == 1:
            # Also check the third bounds omitted by singles before replay.
            if core(ds)[0] == demands:
                replay(ds, counts)


def sparse_lists(limit, prefix=(), room=Fraction(2, 5)):
    for d in range(prefix[-1] if prefix else 3, limit+1):
        cost = Fraction(1, d)
        if cost <= room:
            ds = prefix + (d,)
            yield ds
            if room-cost >= Fraction(1, limit):
                yield from sparse_lists(limit, ds, room-cost)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=14)
    parser.add_argument("--trials", type=int, default=50)
    args = parser.parse_args()
    counts = Counter()
    for ds in sparse_lists(args.limit):
        check_prefix(ds, counts)
    for ds in [(3, 5, 6, 6, 9), (3, 5, 6, 6, 9, 100), (6, 6)+(13,)*6+(20,)*3,
               (15,)*5+(54,)*27+(81,)*13, (20, 40)]:
        replay(ds, counts)
    check_counts(args.limit, counts)
    interval_obstruction()
    for k in range(3, 13):
        sharpness(k)
    random_profiles(Random(184362), args.trials, counts)
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
