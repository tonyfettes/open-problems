#!/usr/bin/env python3
"""Direct calendar checks for the e=4 proof. Run with Python 3.10 or later."""

import argparse
from collections import Counter
from random import Random

from check_extra_horizon import available
from check_mixed_horizon import density
from check_second_visit_exchange import audit, core, restore
from check_slack_chains import ordinary


def need(row):
    return max(t - u for u, t in zip((0,) + row, row))


def check(w, s, bs, cs, name, triples, pairs):
    singles = available(pairs, triples, 3 * w + 4)
    rows = sorted(triples, key=need) + sorted(pairs, key=need) + singles
    ds = [w + v for v in s] + bs + cs
    counts = [3] * len(s) + [2] * len(bs) + [1] * len(cs)
    audit(rows, ds, counts)
    return name, rows


def fixed(w, low, high, holes=()):
    return [(x, w + x, 2 * w + x) for x in range(low, high + 1) if x not in holes]


def early(n):
    return [(2 * i + 1, 2 * i + 2) for i in range(n)]


def upward(w, p, s, y, z):
    """Take the W vacancy back to y in both rows and to z in the third."""
    assert p + 3 <= z <= y <= w
    rest = s.copy()
    for cost in (1, 1, 2):
        rest.remove(next(u for u in rest if u >= cost))
    start = w
    changes = {}
    for stop in (y, z):
        while start > stop:
            gap = min(start - stop, rest.pop())
            assert gap > 0
            x = start - gap
            changes[x] = (w + (start if stop == y else x), 2 * w + start)
            start = x
    triples = [(x, *changes.get(x, (w + x, 2 * w + x))) for x in range(p + 3, w)]
    return triples


def three(w, s, bs, cs):
    p, b, t = w - len(s), len(bs), 3 * w + 4
    assert p >= 1 and 1 <= b <= 5
    if b == 1:
        if cs[-1] > 3 * w:
            y = min(w, bs[0] - w + 3)
            pairs = [(w + 3, 2 * w + y)]
            tail, z = 1, y
            name = "single last"
        else:
            y = (w + 4) // 2
            z = min(y, cs[-1] - 2 * w)
            pairs = [(w + y, t)]
            tail = 0
            name = "two stages" if z < y else "one pair"
    else:
        y = z = min(w, bs[-2] - w)
        tail = 0
        pairs = [(w + y, t), (w + 3, 2 * w + y)]
        v = min(p - 1, b - 2)
        pairs += [(w + i, 2 * w + i) for i in range(4, 4 + v)]
        pairs += early(b - 2 - v)
        name = "paired chain"
    triples = upward(w, p, s, y, z)
    triples += [(w + j - 1, 2 * w + j, 3 * w + j + tail) for j in (1, 2, 3)]
    return check(w, s, bs, cs, name, triples, pairs)


def two_holes(w, s, cs):
    p = w - len(s)
    d = max(0, 3 * w - cs[-1], 3 * w - 1 - cs[-2])
    assert sum(v > 0 for v in s) >= 4 + d
    triples = [(x, w + x + (x >= w - d - 1), 2 * w + x + 2 * (x >= w - d - 1))
               for x in range(p + 3, w - 1)]
    triples += [(w + j - 2, 2 * w + j - 1, 3 * w + j) for j in range(1, 5)]
    return check(w, s, [], cs, "two holes", triples, [])


def three_qualify(w, s, bs, cs):
    p, b = w - len(s), len(bs)
    if b == 0 and cs[-1] >= 3 * w + 1:
        rows = fixed(w, p + 4, w)
        rows += [(w + i, 2 * w + i, 3 * w + i + 1) for i in range(1, 4)]
        return check(w, s, bs, cs, "shifted three", rows, [])
    if not b:
        assert p >= 1 and sum(v > 0 for v in s) >= 4
        y = cs[-1] - 2 * w
        rows = ordinary(w, range(p + 4, w), s[:-4], w, y)
        rows += [(w + i - 1, 2 * w + i, 3 * w + i) for i in range(1, 5)]
        return check(w, s, bs, cs, "single hole", rows, [])
    assert b == 1
    z = (w + 4) // 2
    y = min(z, cs[-1] - 2 * w)
    cols = [x for x in range(max(4, p + 3), w + 1) if x != z]
    rows = [(1, 2, 3)] if not p else []
    rows += ordinary(w, cols, s[int(not p):-3], z, y)
    rows += [(w + i, 2 * w + i, 3 * w + i) for i in range(1, 4)]
    return check(w, s, bs, cs, "vertical three", rows, [(w + z, 3 * w + 4)])


def late(w, s, bs, cs):
    p, b, t = w - len(s), len(bs), 3 * w + 4
    z = (w + 4) // 2
    h = sum(v > 0 for v in s)
    if b == 1:
        triples = fixed(w, p + 3, w) + [(w + 1, 2 * w + 1, t - 2),
                                        (w + 2, 2 * w + 2, t)]
        pairs = [(w + 3, 2 * w + 3)]
        name = "two late singles"
    elif h >= 2:
        assert 2 <= b <= 4
        triples = fixed(w, p + 2, w, [z])
        triples += [(w + i, 2 * w + i, 3 * w + i + 1) for i in (1, 2)]
        pairs = [(w + z, t), (w + 3, 2 * w + z)] + early(b - 2)
        name = "one late single"
    elif b == 3:
        triples = fixed(w, p + 1, w, [z]) + [(w + 1, 2 * w + 1, t - 1)]
        pairs = [(w + z, t), (w + 2, 2 * w + z), (1, 2)]
        name = "one long three pairs"
    else:
        assert b in (4, 5, 6)
        r = 3 if b == 6 else 2
        high = list(range(z - (r == 3), z + 2))
        triples = [(w + 1, 2 * w + 1, t - r)]
        triples += fixed(w, p + 2 - r + (r == 3), w, high)
        if r == 3:
            triples.append((1, 2, 3))
        pairs = [(w + i + 2, 2 * w + x) for i, x in enumerate(high)]
        pairs += [(w + x, t - r + 1 + i) for i, x in enumerate(high)]
        pairs += early(b - 2 * r)
        name = f"one long {b} pairs"
    return check(w, s, bs, cs, name, triples, pairs)


def adjacent(w, s, bs, cs):
    b, p, t = len(bs), w - len(s), 3 * w + 4
    z, h = (w + 4) // 2, s.count(1)
    if b == 4:
        assert p == 2 and h >= w - z + 2
        triples = [(x, w + x + (x >= z), 2 * w + x + 2 * (x >= z))
                   for x in range(4, w - 1)]
        triples += [(w + i - 2, 2 * w + i - 1, 3 * w + i) for i in (1, 2, 3)]
        pairs = [(1, 2), (w + 2, 2 * w + z), (w + 3, 2 * w + z + 1), (w + z, t)]
        name = "adjacent four"
    elif h >= 2 + max(0, 2 * w - bs[-2]):
        y = max(z + 1, w - h + 2)
        assert p >= 3 and w + y <= bs[-2]
        triples = [(x, w + x + (x >= y), 2 * w + x + (x >= y))
                   for x in range(p + 1, w) if x != z]
        triples += [(w, 2 * w + 1, t - 3), (w + 1, 2 * w + 2, t - 2)]
        pairs = [(1, 2), (w + 2, 2 * w + z), (w + 3, 2 * w + y),
                 (w + z, t - 1), (w + y, t)]
        if b > 5:
            pairs += [(z, 2 * w + 3)]
            pairs += [(w + i, 2 * w + i) for i in range(4, p + 1)]
        name = "adjacent two holes"
    else:
        assert b == 8 and p == 5 and h >= 1
        u = max(0, 2 * w - bs[6])
        assert 1 <= u <= 3
        x = w // 2
        y = x + max(2, u)
        triples = fixed(w, 4, w, [x, x + 1, y]) + [(w + 1, 2 * w + 1, t - 3)]
        pairs = [(w + 2, 2 * w + x + 1), (w + 3, 2 * w + y),
                 (x + 1, 2 * w + 2), (w + x + 1, t - 2),
                 (x, 2 * w + 3), (w + x, t - 1), (y, 2 * w + x), (w + y, t)]
        name = "adjacent eight"
    return check(w, s, bs, cs, name, triples, pairs)


def full_columns(w, s, bs, cs):
    m, q = s.count(0), w + 1
    assert len(s) == w
    if bs and s[-1] > 2:
        assert s[-2] == 1 and s[-1] >= m + 2
        z = max(m + 2, 2 * q + 1 - bs[0])
        triples = [(1, 2, q + 1), (q + m + 1, 2 * q + m, 2 * q + m + 1)]
        triples += [(i + 1, q + i, 2 * q + i - 1) for i in range(2, m + 1)]
        triples += fixed(q, m + 2, q, [z])
        return check(w, s, bs, cs, "repeat", triples, [(q + z, 3 * q + 1)])

    # A placeholder in the base list, then spare capacity columns, then
    # two reserved positive labels. Bucket j crosses j and then j-1.
    positive = s[m:].copy()
    last = next(u for u in positive if u >= 2)
    positive.remove(last)
    penultimate = positive.pop(0)
    caps = [u - 1 for u in reversed(positive)]
    head = 0 if bs else cs[-1] - 2 * w - 4
    caps = [head] + caps + [penultimate - 1, last - 1]
    left = m
    slots = []
    for j in range(1, len(caps) - 2):
        take = min(left, caps[j - 1], caps[j])
        slots.extend([j + 1] * take)
        left -= take
    assert not left
    words = []
    for step in range(3):
        word = list(range(m, m + len(caps)))
        for i, after in enumerate(slots):
            word.insert(after + i - step, i)
        words.append(word)
    rows = [[] for _ in range(q)]
    for j, word in enumerate(words):
        for col, label in enumerate(word, 2):
            rows[label].append(j * q + col)
    dummy = rows.pop(m)
    pairs = [tuple(dummy[:2])] if bs else []
    return check(w, s, bs, cs, "insert", list(map(tuple, rows)), pairs)


def route(w, s, bs, cs):
    """Return None for an explicit reduction to a previous theorem."""
    a, b, c = len(s), len(bs), len(cs)
    p, h = w - a, sum(u > 0 for u in s)
    assert 2 * b + c == 3 * p + 4
    if a + b + c <= max(30, w + 2) or b + c >= 3 * a or w >= 4 * (p + h) or not h:
        return None
    if c < 4 and b >= 9:
        return None
    if s[-1] == 1:
        if c in (1, 2, 3) and 4 <= b < 9:
            return adjacent(w, s, bs, cs)
        return None
    if c < 4 and b >= 6:
        assert h >= 2
        return None
    if c >= 4 and ((h >= 2 and min(b, p) >= 4) or min(b, p) >= 6):
        return None
    assert b <= 6 and w >= 15
    if h == 1:
        assert c >= 4 and b >= 3
        return late(w, s, bs, cs)
    q3 = h >= 3 and s[-2] >= 2 and s[-1] >= 3
    if h >= 4 and q3 and s[-3] >= 2 and s[-2] >= 3 and s[-1] >= 4:
        return None
    if b >= 2:
        if q3 and ((c < 4 and b >= 3) or (c >= 4 and p >= 2)):
            return None
        if c >= 4 and cs[-1] > 3 * w:
            return late(w, s, bs, cs)
        assert h >= 3
        return three(w, s, bs, cs)
    if q3 and (p or b or cs[-1] > 3 * w):
        return three_qualify(w, s, bs, cs)
    if not p:
        return full_columns(w, s, bs, cs)
    if not b:
        return two_holes(w, s, cs)
    if h == 2 or (cs[-2] >= 3 * w + 1 and cs[-1] >= 3 * w + 3):
        return late(w, s, bs, cs)
    return three(w, s, bs, cs)


def minimum(w, b, c):
    t = 3 * w + 4
    return ([(t + i) // 2 for i in range(1, b + 1)],
            [(2 * (t + i) + 1) // 3 for i in range(1, c + 1)])


def random_tests(limit, trials):
    rng = Random(401)
    stats = Counter()
    for _ in range(trials):
        w = rng.randint(15, limit)
        if rng.randrange(2):
            p, b = rng.choice([(0, 0), (0, 1), (1, 2), (1, 3), (2, 4), (2, 5),
                               (3, 5), (3, 6), (4, 7), (5, 8)])
        else:
            p = rng.randint(0, w // 2)
            b = rng.randint(0, min(6, (3 * p + 4) // 2))
        a, c = w - p, 3 * p + 4 - 2 * b
        bs, cs = minimum(w, b, c)
        if cs and cs[-1] > 3 * w + 3:
            continue
        bs = sorted(rng.randint(x, 2 * w + 2) for x in bs)
        if rng.randrange(3) == 0:
            bs = [2 * w + 2] * b
        if c:
            top = rng.choice([3 * w + 3, 3 * w, rng.randint(cs[-1], 3 * w + 3)])
            cs = [max(x, top) for x in cs]
        h = rng.randint(1, a - 1)
        s = [0] * (a - h) + [1] * h
        cap = (w + 2) // 2
        kind = rng.randrange(6)
        if kind in (1, 2):
            s[-1] = rng.randint(2, cap)
        if kind == 2 and h > 1:
            s[-2:] = sorted([s[-1], rng.randint(2, cap)])
        if kind >= 3:
            d = rng.randint(1, h)
            s[-d:] = sorted(rng.randint(2, 2 + (kind == 5)) for _ in range(d))
        ds = [w + v for v in s] + bs + cs
        if density(ds) > 1 or sum(core(ds)[0]) != 3 * w + 4:
            continue
        try:
            built = route(w, s, bs, cs)
        except Exception:
            print(w, p, b, c, Counter(s), bs, Counter(cs))
            raise
        if built:
            stats[built[0]] += 1
    print("Random mixed calendars", sum(stats.values()), dict(stats))


def targeted():
    # Each tuple specifies the triple slacks, pair and singleton deadlines.
    cases = [
        ("insert", [0]*4 + [2]*22 + [14], [], [57, 58, 59, 59]),
        ("adjacent eight", [0]*18 + [1]*2, [49]*8, [76]*3),
        ("insert", [0]*5 + [1]*5 + [2]*18, [], [84]*4),
        ("insert", [0]*4 + [1]*22 + [14, 15], [], [84]*4),
        ("insert", [0]*2 + [2]*25 + [13], [], [72]*4),
        ("insert", [0]*2 + [1]*3 + [2]*23, [58], [60]*2),
        ("repeat", [0]*2 + [1]*25 + [14], [58], [86]*2),
        ("vertical three", [0]*3 + [1]*10 + [2]*13 + [3]*2, [58], [66]*2),
        ("two holes", [0] + [2]*26, [], [74]*7),
        ("single hole", [0] + [3]*26, [], [74]*7),
        ("shifted three", [0] + [3]*26, [], [87]*7),
        ("one pair", [0] + [2]*26, [58], [81]*5),
        ("single last", [0] + [2]*26, [58], [85]*5),
        ("two late singles", [0] + [2]*26, [58], [87]*5),
        ("two stages", [0] + [2]*26, [58], [64]*5),
        ("one late single", [0] + [2]*25, [58]*2, [87]*6),
        ("paired chain", [0] + [2]*25, [46]*2, [80]*6),
        ("adjacent four", [0] + [1]*25, [58]*4, [87]*2),
        ("adjacent two holes", [0] + [1]*24, [58]*5, [87]*3),
        ("adjacent eight", [0]*18 + [1]*2, [49]*7 + [52], [78]*3),
    ]
    for w, p, b in [(17, 8, 3), (17, 7, 4), (16, 8, 5), (23, 5, 6)]:
        cases.append(("one long three pairs" if b == 3 else f"one long {b} pairs",
                      [0]*(w-p-1) + [(w+2)//2], [2*w+2]*b, [3*w+3]*(3*p+4-2*b)))
    for expected, s, bs, cs in cases:
        p = (2 * len(bs) + len(cs) - 4) // 3
        w = p + len(s)
        ds = [w + v for v in s] + bs + cs
        assert density(ds) <= 1, (expected, ds)
        counts, tail = core(ds)
        assert counts == [3] * len(s) + [2] * len(bs) + [1] * len(cs), (expected, ds)
        name, rows = route(w, s, bs, cs)
        assert name == expected, (expected, name)
        restore(ds, rows, tail, Counter())
    print("Targeted full restorations", len(cases))


def tight(limit):
    stats = Counter()
    for w in range(15, limit + 1):
        z = (w + 4) // 2
        for p in range(1, (w + 1) // 2):
            for b in range(1, 6):
                c = 3 * p + 4 - 2 * b
                if c < 0 or (b == 4 and p > 3) or (b == 5 and p not in (2, 3)):
                    continue
                if b == 1 and p + 3 > z:
                    continue
                bs, cs = minimum(w, b, c)
                if cs and cs[-1] > 3 * w:
                    continue
                # Maximal required jump at the second largest pair deadline.
                y = z if b == 1 else bs[-2] - w
                if b == 1:
                    cs[-1] = max(cs[-1], 2 * w + z)
                s = [0] * (y - p - 3) + [1] * (w - y + 2) + [2]
                name, _ = three(w, s, bs, cs)
                stats[name] += 1
        if w < 25:
            continue
        for p, b in [(2, 4), (3, 5), (3, 6), (4, 7), (5, 8)]:
            c = 3 * p + 4 - 2 * b
            bs, cs = minimum(w, b, c)
            low = w - z + 2 if b == 4 else 2
            for h in range(low, w - p):
                ends = bs.copy()
                if b >= 5:
                    ends[-2:] = [max(x, 2*w-h+2) for x in ends[-2:]]
                s = [0] * (w - p - h) + [1] * h
                name, _ = adjacent(w, s, ends, cs)
                stats[name] += 1
        for u in range(1, 4):
            bs, cs = minimum(w, 8, 3)
            bs[6:] = [2*w-u]*2
            name, _ = adjacent(w, [0]*(w-6) + [1], bs, cs)
            stats[name] += 1
    print("Tight mixed calendars", sum(stats.values()), dict(stats))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=80)
    parser.add_argument("--trials", type=int, default=50000)
    args = parser.parse_args()
    if not __debug__ or args.width < 28 or args.trials < 0:
        parser.error("enable assertions and use width >= 28 and trials >= 0")
    targeted()
    tight(args.width)
    random_tests(args.width, args.trials)
