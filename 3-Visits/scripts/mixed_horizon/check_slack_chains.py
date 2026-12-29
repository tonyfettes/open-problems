#!/usr/bin/env python3
"""Audit the new calendars in slack_chains.md and replay full restorations."""

import argparse
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from math import isqrt
from random import Random

from check_extra_horizon import available
from check_mixed_horizon import density
from check_second_visit_exchange import audit, core, restore


def ordinary(w, columns, slacks, z=0, y=0):
    """Move the hole from z to y. Preserve the input label order."""
    assert 0 <= y <= z and len(columns) == len(slacks)
    assert sum(slacks) >= z - y
    free = set(columns)
    assert z not in free and set(range(y, z)) <= free
    result = [None] * len(slacks)
    for i in reversed(range(len(slacks))):
        step = min(slacks[i], z - y)
        if step:
            u = z - step
            free.remove(u)
            result[i] = (u, w + u, 2 * w + z)
            z = u
    assert z == y
    rest = iter(sorted(free))
    for i, row in enumerate(result):
        if row is None:
            u = next(rest)
            result[i] = (u, w + u, 2 * w + u)
    return result


def capacity(slacks, k):
    usable = sorted((s for s in slacks if s >= k), reverse=True)
    return len(usable) % k + sum(usable[k - 1 :: k])


def block(w, columns, slacks, z, k, distance):
    """Choose columns for the k-vacancy moves, leaving other visits fixed."""
    assert 0 <= distance <= capacity(slacks, k)
    free = set(columns)
    assert len(free) == len(slacks)
    assert not free.intersection(range(z, z + k))
    assert set(range(z - distance, z)) <= free
    rows = [None] * len(slacks)
    order = sorted((i for i, s in enumerate(slacks) if s >= k),
                   key=lambda i: -slacks[i])
    for j in range(0, len(order), k):
        if not distance:
            break
        group = order[j : j + k]
        bound = slacks[group[-1]] if len(group) == k else len(group)
        d = min(distance, bound)
        for x, label in enumerate(group[:d], z - d):
            free.remove(x)
            rows[label] = (x, w + x, 2 * w + x + max(k, d))
        z -= d
        distance -= d
    assert distance == 0
    rest = iter(sorted(free))
    for i, row in enumerate(rows):
        if row is None:
            x = next(rest)
            rows[i] = (x, w + x, 2 * w + x)
    return rows


def multiple():
    # Enumerate all bijections between the initial and final occupied sets.
    # With freely assigned labels, sorted jumps must fit sorted capacities.
    total = passed = 0
    for k in range(1, 5):
        for d in range(1, 7):
            jumps = set()
            for perm in permutations(range(k + 1, k + d + 1)):
                steps = tuple(sorted(x - i for i, x in enumerate(perm, 1)))
                if steps[0] >= 0:
                    jumps.add(steps)
            for s in combinations_with_replacement(range(8), d):
                possible = any(all(x <= y for x, y in zip(j, s)) for j in jumps)
                sufficient = capacity(s, k) >= d
                if len(set(s) - {0}) <= 1 and s[-1] >= k:
                    assert possible == sufficient
                if sufficient:
                    assert possible
                    w = k + d
                    rows = block(w, range(1, d + 1), s, d + 1, k, d)
                    singles = available([], rows, 3 * w)
                    assert singles[-k:] == [(2 * w + i,) for i in range(1, k + 1)]
                    audit(rows + singles, [w + x for x in s] + [3 * w] * (3 * k),
                          [3] * d + [1] * (3 * k))
                    passed += 1
                total += 1
    assert capacity([4, 4, 4, 0, 0, 0], 2) < 6
    assert capacity([3, 3, 3, 3, 0, 0], 2) == 6
    print("Block comparisons", total, "including constructed moves", passed)


def singles_layout(w, e, p, k, s, singles):
    a = w - p
    assert len(s) == a and len(singles) == 3 * p + e
    half = k // 2
    y = min([w] + [d - 2 * w + k - i for i, d in enumerate(singles[-k:], 1)])
    assert y >= p + e
    rows = block(w, range(p + e + 1 - k, w - k + 1), s[:-e], w - k + 1, k, w - y)
    rows += [(w + i - k, 2 * w + i - half, 3 * w + i) for i in range(1, e + 1)]
    rows += available([], rows, 3 * w + e)
    audit(rows, [w + v for v in s] + singles, [3] * a + [1] * len(singles))
    return rows


def multiple_layouts(limit):
    total = 0
    for w in range(15, limit + 1):
        for e in range(3, min(10, w // 3) + 1):
            for k in range(1, e + 1):
                p = k + (w + k) % 3
                c = 3 * p + e
                t = 3 * w + e
                singles = [(2 * (t + i) + 1) // 3 for i in range(1, c + 1)]
                if singles[-1] >= t:
                    continue
                s = [0] + [k] * (w - p - e - 1)
                s += [max(k - k // 2, j - k) for j in range(1, e + 1)]
                if capacity(s[:-e], k) < 3 * w - singles[-1]:
                    continue
                singles_layout(w, e, p, k, s, singles)
                total += 1
    s = [0] + [1] * 3 + [2] * 2 + [3] * 18 + [4] * 10
    ds = [36 + v for v in s] + [96] * 12
    assert density(ds) <= 1
    counts, tail = core(ds)
    assert counts == [3] * 34 + [1] * 12
    rows = singles_layout(36, 6, 2, 2, s, [96] * 12)
    assert rows[-2:] == [(95,), (96,)]
    restore(ds, rows, tail, Counter())
    print("Several-vacancy calendars", total, "plus one full restoration")


def filled(w, slacks):
    """All W columns occupied, three singleton placeholders at width W+1."""
    m = slacks.count(0)
    assert 0 < m and len(slacks) == w
    if slacks[-1] == 2:
        assert slacks.count(2) >= m + 1
        base = [w] + list(reversed(range(m, w)))
        words = []
        for j in range(3):
            row = base.copy()
            for i in range(m):
                row.insert(2 * i + 2 - j, i)
            words.append(row)
        name = "insert"
    else:
        assert slacks[-2] == 1 and slacks[-1] >= m + 3
        tail = list(range(m, w - 1))
        short = list(range(m))
        words = [
            [w, 0] + short + tail,
            [w] + short + [w - 1] + tail,
            [w] + short[1:] + [w - 1, w - 1] + tail,
        ]
        name = "repeat"
    dates = [[] for _ in range(w + 3)]
    for j, row in enumerate(words):
        assert len(row) == w + 1
        for i, label in enumerate(row, 1):
            dates[w + j if label == w else label].append(j * (w + 1) + i)
    return name, list(map(tuple, dates))


def layout(w, e, slacks, b, last):
    """New branches only. The caller checks all waits against actual deadlines."""
    p = w - len(slacks)
    t = 3 * w + e
    z = (w + e) // 2
    pairs = []
    if slacks[-2] == 0:
        assert e == 3 and slacks[-1] >= 2 and b in (2, 3) and p >= 4
        assert last > 3 * w
        columns = [i for i in range(p + 1, w + 1) if i != z]
        triples = ordinary(w, columns, slacks[:-1]) + [(w + 1, 2 * w + 1, t)]
        pairs = [(w + z, t - 1), (w + 2, 2 * w + z)]
        if b == 3:
            pairs.append((1, 2))
        name = "one positive"
    elif not b and last <= 3 * w:
        if p == 0:
            assert e == 3
            return filled(w, slacks)
        y = last - 2 * w
        triples = ordinary(w, range(p + e, w), slacks[:-e], w, y)
        triples += [(w + j - 1, 2 * w + j, 3 * w + j) for j in range(1, e + 1)]
        name = "no pairs"
    else:
        assert all(s >= i for i, s in enumerate(slacks[1 - e :], 1))
        if not b:
            triples = ordinary(w, range(p + e, w + 1), slacks[: 1 - e])
            name = "late single"
        else:
            assert b == 1 or (p, b) == (1, 2)
            l = p + e - 1
            v = max(z, l)
            y = min(v, last - 2 * w)
            assert y >= l
            columns = [i for i in range(l, w + 1) if i != v]
            triples = ordinary(w, columns, slacks[: 1 - e], v, y)
            pairs = ([(1, 2)] if b == 2 else []) + [(w + z, t)]
            name = "one pair" if b == 1 else "two pairs"
        triples += [(w + i, 2 * w + i, 3 * w + i + (not b)) for i in range(1, e)]
    return name, triples + pairs + available(pairs, triples, t)


def check(w, e, slacks, b, last, full=False):
    """Use tight earlier deadlines for layout tests, loose ones for replay."""
    p, t = w - len(slacks), 3 * w + e
    c = 3 * p + e - 2 * b
    triples = [w + s for s in slacks]
    assert slacks == sorted(slacks) and slacks[0] == 0 and 2 * triples[-1] <= t - 2
    pairs = [(t + i) // 2 for i in range(1, b + 1)]
    singles = [(2 * (t + i) + 1) // 3 for i in range(1, c + 1)]
    assert singles[-1] <= last < t
    singles[-1] = last
    counts = [3] * len(slacks) + [2] * b + [1] * c
    name, rows = layout(w, e, slacks, b, last)
    audit(rows, triples + pairs + singles, counts)
    if full:
        ds = triples + [(2 * t - 2) // 3] * b + [last] * c
        assert density(ds) <= 1
        actual, tail = core(ds)
        assert actual == counts
        restore(ds, rows, tail, Counter())
    return name


def paths():
    # Check every reachable distance on a contiguous block, including zero.
    total = 0
    for size in range(1, 7):
        for slacks in product(range(4), repeat=size):
            w = size + 1
            for d in range(min(size, sum(slacks)) + 1):
                rows = ordinary(w, range(1, w), slacks, w, w - d)
                singles = [(w,), (2 * w,), (3 * w - d,)]
                audit(rows + singles, [w + s for s in slacks] + [3 * w] * 3,
                      [3] * size + [1] * 3)
                total += 1
    print("Exhaustive vacancy moves", total)


def layouts(limit):
    stats = Counter()
    for w in range(15, limit + 1):
        for m in range(1, (w + 1) // 2):
            s = [0] * m + [1] * (w - 2 * m - 1) + [2] * (m + 1)
            stats[check(w, 3, s, 0, 2 * w + 4)] += 1
            if m + 3 <= (w + 1) // 2:
                s = [0] * m + [1] * (w - m - 1) + [m + 3]
                stats[check(w, 3, s, 0, 2 * w + 4)] += 1
        for p in range(4, (w + 1) // 2):
            for b in (2, 3):
                if 6 * p + 11 - 4 * b > 3 * w + 3:
                    continue
                stats[check(w, 3, [0] * (w - p - 1) + [2], b, 3 * w + 1)] += 1
        for e in range(3, w + 1):
            if e > 3 and w < max(28, e * e):
                break
            for p in range((w + 1) // 2):
                q = [0] * (w - p - e + 1) + list(range(1, e))
                if 6 * p + 4 * e - 1 <= 3 * w + 3:
                    stats[check(w, e, q, 0, 3 * w + 1)] += 1
                if not p:
                    continue
                for b in (0, 1, 2):
                    if b == 2 and (p != 1 or w < 28):
                        continue
                    c = 3 * p + e - 2 * b
                    low = (2 * (3 * w + e + c) + 1) // 3
                    if low > 3 * w:
                        continue
                    z = max(p + e - 1, (w + e) // 2) if b else w
                    for last in sorted({low, max(low, 2 * w + z - 1), 3 * w}):
                        steps = max(0, 2 * w + z - last)
                        # Use as few units as possible for the ordinary labels.
                        n = w - p - e + bool(b)
                        s = [0] * (n - steps) + [1] * steps + [1] * (not b) + list(range(1, e))
                        stats[check(w, e, s, b, last)] += 1
    print("Tight layout audits", sum(stats.values()), dict(stats))


def replay(limit, trials):
    stats = Counter()
    examples = [
        (28, 3, [0] * 4 + [1] * 17 + [2] * 7, 0, 84, "insert"),
        (28, 3, [0] * 4 + [1] * 23 + [10], 0, 84, "repeat"),
        (17, 3, [0] * 8 + [9], 3, 53, "one positive"),
        (28, 3, [0] + [2] * 26, 0, 68, "no pairs"),
        (28, 3, [0] + [2] * 26, 1, 65, "one pair"),
        (28, 3, [0] + [2] * 26, 2, 65, "two pairs"),
        (28, 3, [0] + [2] * 27, 0, 85, "late single"),
        (36, 6, [0] + [4] * 33 + [5], 0, 92, "no pairs"),
    ]
    for w, e, s, b, last, expected in examples:
        name = check(w, e, s, b, last, True)
        assert name == expected
        stats[name] += 1

    rng = Random(3119)
    for _ in range(trials):
        w = rng.randint(28, limit)
        e = rng.randint(3, isqrt(w))
        b = rng.randrange(3)
        p = 1 if b == 2 else rng.randint(1, w // 4)
        c, t = 3 * p + e - 2 * b, 3 * w + e
        k = rng.randint(2, e)
        # One fewer than e qualifying, with the failure at threshold k.
        s = [0] + sorted(rng.randrange(k) for _ in range(w - p - e))
        s += list(range(1, k)) + sorted(rng.randint(e, (w + e - 2) // 2) for _ in range(e - k))
        s.sort()
        if not all(v >= i for i, v in enumerate(s[1 - e :], 1)):
            continue
        assert any(v < i for i, v in enumerate(s[-e:], 1))
        if s.count(0) >= len(s) - e + 1 and b == 2:
            continue
        last = rng.randint((2 * (t + c + b) + 1) // 3, t - 1)
        ds = [w + v for v in s] + [(2 * t - 2) // 3] * b + [last] * c
        if density(ds) <= 1:
            stats[check(w, e, s, b, last, True)] += 1
    print("Full restorations including targeted inputs", sum(stats.values()), dict(stats))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=64)
    parser.add_argument("--trials", type=int, default=5000)
    args = parser.parse_args()
    if not __debug__ or args.width < 28 or args.trials < 0:
        parser.error("enable assertions and use width >= 28 and trials >= 0")
    paths()
    multiple()
    multiple_layouts(args.width)
    layouts(args.width)
    replay(args.width, args.trials)
