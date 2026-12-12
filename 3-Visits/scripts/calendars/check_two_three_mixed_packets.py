"""Six-row constructions for simultaneous bounded perturbations of 2g and 3g."""

from collections import Counter, defaultdict
from random import Random

from check_binary_mixed_packets import packet_rows


def take(pool, n):
    if n > len(pool):
        raise ValueError("packet has too few labels")
    if not n:
        return []
    labels = pool[-n:]
    del pool[-n:]
    return labels


def core_bounds(w):
    budget = 100 * (w + 1) ** 4
    return budget, 2 * budget + 10 * (w + 1) ** 2


def crossing_train(rows, donated, guards, needs, dp, v, np, s, repetitions):
    count = 6 * repetitions
    d = [take(guards if j < 5 else donated, s) if j % np == 0 else []
         for j in range(5 + count)]
    n = [take(needs, v) if i % dp == 0 else [] for i in range(count)]
    for t, row in enumerate(rows):
        for j, block in enumerate(d):
            row.extend(block)
            i = j - 5 + t
            if 0 <= i < count:
                row.extend(n[i])


def lane_rows(periods, shifts):
    """A lane of period p must displace by at most its shift in every p rows."""
    w = max(1, max(map(abs, shifts), default=0))
    donors, needs = defaultdict(list), defaultdict(list)
    tail = []
    for i, (p, s) in enumerate(zip(periods, shifts)):
        if s > 0:
            donors[p, s].append(i)
        elif s < 0:
            needs[p, -s].append(i)
        else:
            tail.append(i)
    guards = {k: take(pool, min(10 * w * w, len(pool))) for k, pool in donors.items()}
    rows = [[] for _ in range(6)]
    for (np, s), negative in needs.items():
        for (dp, v), positive in donors.items():
            reps = min(len(negative) // (6 * v // dp), len(positive) // (6 * s // np))
            if reps:
                crossing_train(rows, positive, guards[dp, v], negative, dp, v, np, s, reps)
    available = [x for pool in donors.values() for x in pool]
    available.extend(x for pool in guards.values() for x in pool)
    for (np, s), negative in needs.items():
        for x in negative:
            payment = take(available, (5 // np) * s)
            for t, row in enumerate(rows):
                pivot = len(payment) - (t // np) * s
                row.extend(payment[:pivot] + [x] + payment[pivot:])
    tail.extend(available)
    for row in rows:
        row.extend(tail)
    return rows


def construct(short_ds, long_ds):
    a, b = list(short_ds), list(long_ds)
    if len(a) % 2 or len(b) % 3:
        raise ValueError("expected two short jobs and three long jobs per respective lane")
    g = len(a) // 2 + len(b) // 3
    shifts = [d - 2 * g for d in a] + [d - 3 * g for d in b]
    w = max(1, max(map(abs, shifts), default=0))
    if w >= g or 9 * sum(shifts[:len(a)]) + 4 * sum(shifts[len(a):]) < 0:
        raise ValueError("width or signed budget outside the hypothesis")
    budget, e = core_bounds(w)
    short = defaultdict(list)
    for i in range(len(a)):
        short[shifts[i]].append(i)
    lo = max((s for s in short if s < 0), key=lambda s: len(short[s]), default=None)
    hi = max((s for s in short if s > 0), key=lambda s: len(short[s]), default=None)
    if lo is None or hi is None or min(len(short[lo]), len(short[hi])) < 4 * e + 4 * w:
        raise ValueError("insufficient repetitions of opposite short offsets")
    long = list(range(len(a), len(a) + len(b)))
    nonpositive = [t for t in long if shifts[t] <= 0]
    active_b = take(nonpositive, 3 * e)
    early = take(short[lo], e)
    positives = (budget - 3 * e * lo + (hi - lo) - 1) // (hi - lo)
    regular = take(short[hi], positives) + take(short[lo], 3 * e - positives)
    active_a = packet_rows({t: shifts[t] for t in regular}, {})
    left, right = take(short[hi], 2 * w), take(short[hi], 2 * w)
    removed = set(active_b)
    lanes, periods, caps = [], [], []
    for p, pool in ((2, [x for values in short.values() for x in values]),
                    (3, [x for x in long if x not in removed])):
        pool.sort(key=shifts.__getitem__)
        for i in range(0, len(pool), p):
            members = pool[i:i + p]
            assert len(members) == p
            lanes.append(members)
            periods.append(p)
            caps.append(shifts[members[0]])
    assert sum((6 // p) * s for p, s in zip(periods, caps)) >= budget
    rows = lane_rows(periods, caps)
    active = ([t for t in early for _ in range(3)], active_a[0], active_b,
              active_a[1], active_b, active_a[2])
    word = []
    for t, row in enumerate(rows):
        word.extend(left[t % 2::2])
        word.extend(active[t])
        word.extend(lanes[i][t % periods[i]] for i in row)
        word.extend(right[t % 2::2])
    seen = Counter()
    for t in word.copy():
        if t >= len(a):
            seen[t] += 1
            if seen[t] == 2:
                word.append(t)
    return word


def verify_core(ps, ss):
    rows = lane_rows(ps, ss)
    pos = [{v: j for j, v in enumerate(row)} for row in rows]
    for row in rows:
        assert len(row) == len(ps) and len(set(row)) == len(ps)
    for i, (p, s) in enumerate(zip(ps, ss)):
        assert all(pos[t + p][i] - pos[t][i] <= s for t in range(6 - p))


def verify(a, b):
    ds = a + b
    seen = [0] * len(ds)
    last = [0] * len(ds)
    for day, t in enumerate(construct(a, b), 1):
        assert day - last[t] <= ds[t]
        last[t] = day
        seen[t] += 1
    assert all(v == 3 for v in seen)


def check():
    rng = Random(236217)
    tests = 0
    for w in range(1, 7):
        for dp in (2, 3):
            for np in (2, 3):
                for s in range(1, w + 1):
                    for v in range(1, w + 1):
                        n = 6 * v + rng.randrange(8)
                        k = 12 * w * w + 4 * w * n
                        ps = [dp] * k + [np] * n
                        ss = [v] * k + [-s] * n
                        verify_core(ps, ss)
                        tests += 1
    for w in (1, 2):
        _, e = core_bounds(w)
        k = 4 * e + 4 * w
        short = [-w] * k + [w] * (k + 2)
        long = [-w, 0, w] * (3 * e)
        rng.shuffle(short)
        rng.shuffle(long)
        g = len(short) // 2 + len(long) // 3
        verify([2 * g + s for s in short], [3 * g + s for s in long])
    print("Verified core calendars / full mixed instances:", tests, 2)


if __name__ == "__main__":
    check()
