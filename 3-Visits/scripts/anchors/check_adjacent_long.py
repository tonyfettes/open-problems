#!/usr/bin/env python3
"""Audit the long-horizon shift, including the small count check."""

import argparse
from collections import Counter
from fractions import Fraction as F
from random import Random
from check_second_visit_exchange import audit, core, restore

EXCEPTIONS = {(8, 6, 3, 7, 1), (13, 10, 5, 12, 1), (32, 24, 13, 31, 1)}


def finite():
    cases = set()
    tested = 0
    for w in range(5, 228):
        for M in range(1, w // 4 + 1):
            e = w - M
            for d in range(M + 1):
                b = e + d
                for c in range(1, min(e, 2 * (M - d) + 1)):
                    if (e + 2 * d + c) % 3:
                        continue
                    r = (e + 2 * d + c) // 3
                    s = r % 2
                    Z = max(0, M // 2 - d - s)
                    if b + c >= w + s + 2 * Z or b + c >= 3 * (w - r):
                        continue
                    tested += 1
                    k = (e - c + s) // 2
                    B = 2 * w + Z + k - 1
                    C = 3 * w + e - 1
                    # Multiply the necessary density inequality by W(W+1)BC.
                    if (w + 1) * B * C + (w - r - 1) * w * B * C + w * (w + 1) * (
                        b * C + c * B
                    ) <= w * (w + 1) * B * C:
                        cases.add((w, e, r, b, c))
    assert tested == 869378 and cases == EXCEPTIONS
    print("integer counts", tested, "exceptions", sorted(cases))


def layout(w, e, r, b, c, exception=False):
    a = w - r
    s = r % 2
    P = (3 * r + 1) // 2
    m = P - s
    k = b - m
    Z = max(0, (w - e) // 2 - (b - e) - s)
    if exception:
        assert (w, e, r, b, c) in EXCEPTIONS
        triples = [(i, w + i, 2 * w + i) for i in range(m + 1, w + 1)]
        triples.extend((x, x + 1, x + 2) for x in range(1, m, 3))
        starts = [m] + list(range(w + 1, w + m + 1)) + list(range(2 * w + 1, 2 * w + k))
        returns = (
            [2 * w + k]
            + list(range(2 * w + k + 2, 2 * w + m + 1))
            + list(range(3 * w + 1, 3 * w + e + 1))
        )
        singles = [(2 * w + k + 1,)]
    else:
        triples = [(i, w + i, 2 * w + i) for i in range(1, w + 1) if not Z < i <= Z + P]
        days = list(range(Z + 1, Z + P + 1)) + ([w + Z + 1] if s else [])
        assert len(days) % 3 == 0
        triples.extend(tuple(days[i : i + 3]) for i in range(0, len(days), 3))
        starts = [w + Z + s + i for i in range(1, m + 1)]
        starts.extend(2 * w + Z + i for i in range(1, k + 1))
        returns = [2 * w + Z + i for i in range(k + c + 1, P + 1)]
        returns.extend(range(3 * w + 1, 3 * w + e + 1))
        singles = [(2 * w + Z + k + i,) for i in range(1, c + 1)]
    assert len(triples) == a and len(starts) == len(returns) == b
    return triples + list(zip(starts, returns, strict=True)) + singles


def check(w, e, r, b, c, exception=False, full=False):
    t = 3 * w + e
    a = w - r
    s = r % 2
    m = 3 * r // 2
    Z = max(0, (w - e) // 2 - (b - e) - s)
    pairs = [(t + i) // 2 for i in range(1, b + 1)]
    if not exception:
        for i in range(1, b - m + 1):
            pairs[m + i - 1] = max(pairs[m + i - 1], 2 * w + Z + i)
    singles = [(2 * (t + i) + 1) // 3 for i in range(1, c + 1)]
    counts = [3] * a + [2] * b + [1] * c
    rows = layout(w, e, r, b, c, exception)
    audit(rows, [w] * a + pairs + singles, counts)
    if full:
        ds = [w] + [w + 1] * (a - 1) + [(2 * t - 2) // 3] * b + [t - 1] * c
        assert sum(F(n, d) for d, n in Counter(ds).items()) <= 1
        actual, tail = core(ds)
        assert counts == actual
        restore(ds, rows, tail, Counter())


def test(limit, trials):
    for case in sorted(EXCEPTIONS):
        check(*case, exception=True, full=True)
    grid = Counter()
    for w in range(5, limit + 1):
        for e in range((3 * w + 3) // 4, w):
            for c in range(1, e):
                for d in range((e + c) % 3, (3 * w - 2 * e - 2 * c + 2) // 3, 3):
                    b = e + d
                    r = (e + 2 * d + c) // 3
                    if b + c >= 3 * (w - r) or r >= w - 1:
                        continue
                    check(w, e, r, b, c)
                    grid["calendars"] += 1
                    grid["shifted"] += int((w - e) // 2 > d + r % 2)
    rng = Random(280463)
    sample = Counter()
    for _ in range(trials):
        w = rng.randint(25, 1200)
        e = rng.randrange((7 * w + 9) // 10, w)
        if e * e + 2 * w * e - 2 * w * w < 3 * (4 * w + e):
            continue
        c = rng.randrange(1, e)
        top = (3 * w - 2 * e - 2 * c - 1) // 3
        if top < (e + c) % 3:
            continue
        d = rng.randrange((e + c) % 3, top + 1, 3)
        b = e + d
        r = (e + 2 * d + c) // 3
        if b + c >= 3 * (w - r) or r >= w - 1:
            continue
        cap = (6 * w + 2 * e - 2) // 3
        if F(1, w) + F(w - r - 1, w + 1) + F(b, cap) + F(c, 3 * w + e - 1) > 1:
            continue
        full = sample["calendars"] % 200 == 0
        check(w, e, r, b, c, full=full)
        sample["calendars"] += 1
        sample["restored"] += full
        sample["below 3/4"] += 4 * e < 3 * w
    print("three exceptional restorations, grid", dict(grid), "seeded", dict(sample))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=24)
    parser.add_argument("--trials", type=int, default=100)
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    finite()
    test(args.limit, args.trials)
