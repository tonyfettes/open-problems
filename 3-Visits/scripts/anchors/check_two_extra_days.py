#!/usr/bin/env python3
"""Check the two-extra-day construction and the two adjacent three-day layouts."""

import argparse
from collections import Counter
from itertools import combinations_with_replacement

from check_second_visit_exchange import audit, core, restore
from check_extra_horizon import available, build, crossing, flexible
from check_mixed_tail import few, shifted
from check_mixed_horizon import density
from check_splitting_pairs import split, compress
from check_wrapped_rows import band
from check_minimum_minus_two import construct


def adjacent(w, p, h, b):
    """Two tail triples, then shift the h-2 rightmost remaining columns."""
    y = w + 2 - h
    assert 1 <= p and 2 * p < w and 2 <= h < w - p and b in (0, 1)
    triples = [(x, w + x + (x >= y), 2 * w + x + (x >= y)) for x in range(p + 2, w)]
    triples += [(w, 2 * w + 1, 3 * w + 1), (w + 1, 2 * w + 2, 3 * w + 2)]
    pairs = [(w + p + 1, 2 * w + y)] if b else []
    return triples + pairs + available(pairs, triples, 3 * w + 2)


def width_six():
    return [
        (5, 11, 17),
        (4, 10, 16),
        (6, 13, 20),
        (9, 19),
        (7, 18),
        (8, 15),
        (1, 12),
        (2, 3),
        (14,),
    ]


def calendar(ds, counts):
    w = ds[0]
    a, b, c = (counts.count(i) for i in (3, 2, 1))
    t, p, n = sum(counts), w - a, len(ds)
    assert 3 * w + 2 == t and 0 <= p and 2 * b + c == 3 * p + 2
    if n <= w + 2:
        if n <= w + 1 or ds[-1] <= n + 1:
            word = band(ds, Counter())
        else:
            word, _ = construct(ds)
        rows = [tuple(i for i, k in enumerate(word, 1) if k == j) for j in range(n)]
        audit(rows, ds, [3] * n)
        return "minimum", compress([r[:k] for r, k in zip(rows, counts, strict=True)])
    if ds[a - 1] == w:
        return "split", split(ds, counts, density(ds[a:]), Counter())
    if b + c >= 3 * a:
        v = (t - b) // 2
        triples = [(i, a + i, 2 * a + i) for i in range(1, a + 1)]
        pairs = [(v + i, t - b + i) for i in range(1, b + 1)]
        return "counts", triples + pairs + available(pairs, triples, t)
    if c < 2:
        if b >= 6:
            if 2 * (b - 4) <= w:
                return "shift0", shifted(w, a, b, c, 2, 0)
            return "even", few(w, a, b, c, 2)
        assert (p, b, c) == (3, 5, 1) and w >= 6
        if w == 6:
            return "width6", width_six()
        return "shift1", shifted(w, a, b, c, 2, 1)
    if b >= 2:
        return "crossing", sum(crossing(w, a, b, 2, 1, Counter()), [])
    h = sum(d > w for d in ds[:a])
    assert h >= 2 and 2 * p < w
    if ds[a - 1] >= w + 2:
        return "qualify", sum(flexible(w, a, b, 2, Counter()), [])
    return "adjacent", adjacent(w, p, h, b)


def replay(limit):
    stats = Counter()
    missed = Counter()
    for n in range(2, limit + 1):
        for tup in combinations_with_replacement(range(2, 3 * n + 1), n):
            if tup[0] >= n or density(tup) > 1:
                continue
            ds = list(tup)
            counts, tail = core(ds)
            if sum(counts) != 3 * ds[0] + 2:
                continue
            a, b = counts.count(3), counts.count(2)
            k = n - counts.count(0)
            old = build(ds[0], 2, ds[:a], ds[a : a + b], ds[a + b : k], Counter())
            case, rows = calendar(ds[:k], counts[:k])
            audit(rows, ds[:k], counts[:k])
            restore(ds, rows + [()] * (n - k), tail, Counter())
            stats[case] += 1
            if old is None:
                missed[case] += 1
    print("Full restorations", sum(stats.values()), dict(stats))
    print("Outside the original extra-day checker", sum(missed.values()), dict(missed))
    if limit == 7:
        assert (sum(stats.values()), sum(missed.values())) == (641, 53)


def targeted():
    # For each tuple (W, p, h, b), take h adjacent long triples, and
    # put all pairs and singles at their largest retained deadlines.
    cases = [
        ("split", 5, 3, 0, 4),
        ("counts", 5, 3, 1, 4),
        ("width6", 6, 3, 1, 5),
        ("shift1", 7, 3, 1, 5),
        ("shift0", 8, 4, 1, 7),
        ("even", 11, 6, 1, 10),
        ("crossing", 4, 2, 1, 3),
        ("adjacent", 5, 1, 3, 1),
        ("adjacent", 7, 1, 5, 0),
    ]
    for case, w, p, h, b in cases:
        a, c = w - p, 3 * p + 2 - 2 * b
        ds = [w] * (a - h) + [w + 1] * h + [2 * w] * b + [3 * w + 1] * c
        assert density(ds) <= 1
        counts, tail = core(ds)
        assert counts == [3] * a + [2] * b + [1] * c
        route, rows = calendar(ds, counts)
        assert route == case
        restore(ds, rows, tail, Counter())
    print("Targeted full restorations", len(cases))


def stress(limit):
    # Use only the lower bounds used by the new layouts. The synthetic
    # mixed deadlines need not be realizable by an original instance.
    audit(width_six(), [6, 6, 7, 10, 11, 11, 12, 12, 14], [3] * 3 + [2] * 5 + [1])
    stats = Counter()
    for w in range(3, limit + 1):
        t = 3 * w + 2
        for p in range(1, (w + 1) // 2):
            a = w - p
            for h in range(2, a):
                for b in (0, 1):
                    c = 3 * p + 2 - 2 * b
                    if b + c >= 3 * a:
                        continue
                    # Necessary density bound, charging 2W and 3W+1.
                    if c * w * 2 * (w + 1) > (3 * w + 1) * (
                        (2 * p - b) * (w + 1) + 2 * h
                    ):
                        continue
                    ds = [w] * (a - h) + [w + 1] * h + [(t + 1) // 2] * b
                    singles = [(2 * (t + i) + 1) // 3 for i in range(1, c + 1)]
                    if not b:
                        singles[-1] = max(singles[-1], 3 * w + 2 - h)
                    audit(
                        adjacent(w, p, h, b), ds + singles, [3] * a + [2] * b + [1] * c
                    )
                    stats[b] += 1
    if limit == 100:
        assert stats == {0: 24952, 1: 52664}
    print("Adjacent layouts by pair count", dict(stats), "and one width-six layout")


def third_day(w, p, h):
    """The two remaining adjacent profiles at e=3 after the count reductions."""
    assert p in (2, 3) and w >= 27 and 2 <= h < w - p
    z = (w + 4) // 2
    y = max(z + 1, w + 2 - h)
    triples = [
        (x, w + x + (x >= y), 2 * w + x + (x >= y)) for x in range(p + 1, w) if x != z
    ]
    triples += [(w, 2 * w + 1, 3 * w + 1), (w + 1, 2 * w + 2, 3 * w + 2)]
    pairs = [(1, 2), (w + 2, 2 * w + z)]
    if p == 3:
        pairs.append((w + 3, 2 * w + 3))
    pairs += [(w + z, 3 * w + 3), (w + y, 2 * w + y)]
    return triples + pairs + available(pairs, triples, 3 * w + 3)


def third_day_tests(limit):
    checked = restored = 0
    for w in range(27, limit + 1):
        t = 3 * w + 3
        for p in (2, 3):
            a, b, c = w - p, p + 2, p - 1
            counts = [3] * a + [2] * b + [1] * c
            for h in range(1, a):
                triples = [w] * (a - h) + [w + 1] * h
                ds = triples + [2 * w + 1] * b + [3 * w + 2] * c
                if density(ds) > 1:
                    continue
                assert h >= 2
                z = (w + 4) // 2
                y = max(z + 1, w + 2 - h)
                assert density(triples + [w + y - 1] * b + [3 * w + 2] * c) > 1
                pairs = [(t + i) // 2 for i in range(1, b + 1)]
                pairs[-1] = max(pairs[-1], w + y)
                singles = [(2 * (t + i) + 1) // 3 for i in range(1, c + 1)]
                rows = third_day(w, p, h)
                audit(rows, triples + pairs + singles, counts)
                checked += 1
                if w in (27, 28, limit):
                    actual, tail = core(ds)
                    assert actual == counts
                    restore(ds, rows, tail, Counter())
                    restored += 1
    print("Three-day layouts", checked, "including full restorations", restored)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tasks", type=int, default=7)
    parser.add_argument("--width", type=int, default=100)
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    replay(args.tasks)
    targeted()
    stress(args.width)
    third_day_tests(args.width)
