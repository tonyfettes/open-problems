#!/usr/bin/env python3
"""Construct and audit the new cases of maximum_plus_two.md.

Tasks have maximum deadline D=n+2 and minimum below n-1. No search for
schedules. The generator enumerates profiles using exact integer weights.
The constructor treats tasks in nondecreasing order of deadline.
"""

import argparse
import math
import random
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "calendars"))
from verify_theorems import clock_2deadlines, verify_schedule


def beta(n):
    return Fraction(1) + Fraction(2, n ** 3 - n)


def density(ds):
    return sum(Fraction(count, d) for d, count in Counter(ds).items())


def construct(ds, *, allow_freeze=True):
    """Return the physical word and branch information."""
    n = len(ds)
    D = n + 2
    assert n >= 3 and 0 < ds[0] < n - 1 and ds[-1] == D
    assert ds == sorted(ds)
    g = [D - d for d in ds]
    G = g[0]
    u, v = g.count(1), g.count(0)
    r = n - u - v
    H = sum(h - 2 for h in g[:r])
    assert G >= 4 and u + 2 * v >= H + 1
    if g[1] <= 2:
        assert u + v >= 2
        return [0] * 3 + list(range(1, n)) * 3, "direct"
    if g.count(G) == n - v:
        assert (n - v) * G <= 2 * (D - G)
        return clock_2deadlines(3, D - G, n - v, D, v), "two classes"
    assert n >= 5 and 2 * g[1] < D and G + g[1] <= D
    B = max(3, g[3])
    L, R = D + 1 - g[1], D + 2 - max(2, g[2])
    assert 3 <= B <= g[1] <= D - G
    active = [1, 2, B]
    used = set(active)
    pairs = {}
    # count w inserted unit deficits, and all excess K over exact increments
    K = w = 0
    # Variables for the prefix and count estimates in the note.
    S = G
    remaining = sum(h - 1 for h in g[1:r])
    frozen = ""
    filled = False

    def record(task, slot, p):
        nonlocal K
        q = active[slot]
        h = g[task]
        assert task not in pairs and p not in used
        assert q + h <= p <= D - h
        K += p - q - h
        used.add(p)
        pairs[task] = p, q
        active[slot] = p
        active.sort()

    def state(i):
        a, b, c = active
        ell = a - i - w  # i-1 main tasks plus w unit tasks processed
        m = v - ell
        assert 1 <= m <= v and 1 <= a < b < c <= D
        assert a + b + c == 3 + B - G + S + K + w
        assert D - c >= remaining + b - K + G - B - m
        if i >= 2:
            assert a - K >= 2 and b - K >= B
        if i >= 3:
            assert a - K >= B - 1
        if filled:
            assert m == 1 and c <= L
        return a, b, c, m

    for i in range(1, r):
        h = g[i]
        a, b, c, m = state(i)
        if allow_freeze and b > L:
            assert a <= L and b <= R and not w and i >= 3
            assert a + b - K >= D + 1 + B - G
            frozen = "freeze two"
            break
        if min(b - a, h) > m:
            count = b - a - m
            assert u - w >= count
            for _ in range(count):
                record(r + w, 0, active[0] + 1)
                w += 1
            a = active[0]
            assert b - a == m < h
            filled = True
        p = a + h
        while p in active:
            p += 1
        extra = p - a - h
        assert 0 <= extra <= 2
        if allow_freeze and p > R:
            assert a <= L and b <= R and not w and i >= 3
            assert a + b - K >= D - h + 2 + B - G
            assert S + h > D
            frozen = "freeze before crossing"
            break
        if w:
            assert b - a == m and c - K >= h + 1 + extra
        elif i >= 2:
            assert 2 * a + h + 2 * extra <= S + 1
        record(i, 0, p)
        S += h
        remaining -= h - 1

    if not frozen:
        a, b, c, m = state(r)
        if allow_freeze and b > L:
            assert not w and a <= L and b <= R and r >= 3
            assert a + b - K >= D + 1 + B - G
            frozen = "freeze at units"
            i = r
    if frozen:
        for task in range(i, n - v):
            record(task, 2, active[2] + g[task])
    else:
        left = u - w
        for slot in range(3):
            while w < u and (slot == 2 or active[slot] + 1 < active[slot + 1]):
                record(r + w, slot, active[slot] + 1)
                w += 1
        assert active[2] == max(c, a + left + 2)
    if allow_freeze:
        assert active[0] <= L and active[1] <= R and active[2] <= D - 1

    # Untouched columns belong to the D tasks. Complete by earliest due
    # date, then compact. The imported verifier only sees this final word.
    unused = [p for p in range(1, D + 1) if p not in used]
    assert len(unused) == v
    for task, p in enumerate(unused, n - v):
        pairs[task] = p, p
    assert sorted(pairs) == list(range(1, n))
    at = [None] * (3 * D + 1)
    at[1] = at[2] = at[B] = 0
    due = []
    crosses = [0] * (D + 2)
    for task, (p, q) in pairs.items():
        assert at[p] is None and at[D + q] is None
        at[p] = at[D + q] = task
        due.append((2 * D + q - g[task], task))
        crosses[max(0, q - g[task])] += 1
        crosses[q] -= 1
    total = 0
    for change in crosses:
        total += change
        assert total <= 3
    assert [q for q in range(1, D + 1) if at[D + q] is None] == active
    day = D + 1
    for deadline, task in sorted(due):
        while at[day] is not None:
            day += 1
        if day > deadline and not allow_freeze:
            return None, (active, deadline, day)
        assert day <= deadline
        at[day] = task
    word = [x for x in at if x is not None]
    return word, frozen or ("fill" if filled else "plain")


def profiles(D):
    # D=n+2 occurs at least once. Build the nonzero deficits in decreasing
    # order, charging integer weights proportional to g/(D-g).
    n = D - 2
    den = n ** 3 - n
    unit = math.lcm(*range(1, D + 1)) * den
    weights = [g * unit // (D - g) for g in range(D)]
    prefix = []

    def extend(high, left):
        if prefix:
            yield [D - g for g in prefix] + [D] * (n - len(prefix))
        if len(prefix) < n - 1:
            for g in range(1 if prefix else 4, high + 1):
                if weights[g] > left:
                    break
                prefix.append(g)
                yield from extend(g, left - weights[g])
                prefix.pop()

    yield from extend(D - 1, 2 * unit + 2 * D * (unit // den))


def samples(rng, trials):
    for _ in range(trials):
        D = rng.randint(10, 500)
        gs = []
        left = Fraction(2)
        while len(gs) < D - 3:
            high = int(D * left / (1 + left))
            if high < 1:
                break
            g = rng.randint(1, rng.choice([high, min(8, high)]))
            count = min(D - 3 - len(gs), int(left * (D - g) / g))
            count = rng.choice([count, rng.randint(1, count)])
            gs.extend([g] * count)
            left -= Fraction(count * g, D - g)
        if gs and max(gs) >= 4:
            yield sorted([D - g for g in gs] + [D] * (D - 2 - len(gs)))


def regressions():
    for ds, expected, miss in [
        ([5, 5, 7, 8, 9, 9, 9], "plain", None),
        ([210, 210, 217, 219] + [227] * 195 + [229] * 28,
         "freeze two", ([212, 213, 214], 440, 441)),
        ([313] * 3 + [324] + [334] * 291 + [336] * 39,
         "freeze before crossing", ([315, 316, 317], 650, 651)),
        ([210, 210, 211, 217] + [223] * 195 + [224] + [225] * 23,
         "freeze at units", None),
    ]:
        assert check(ds) == expected
        if miss:
            assert construct(ds, allow_freeze=False) == (None, miss)
    print("ceiling and freeze regressions passed")


def check(ds):
    assert density(ds) <= beta(len(ds))
    word, branch = construct(ds)
    verify_schedule(3, ds, word)
    return branch


def audit(label, vectors):
    counts = Counter()
    for ds in vectors:
        try:
            counts[check(ds)] += 1
        except AssertionError:
            print("failure", ds)
            raise
    print(label, sum(counts.values()), dict(sorted(counts.items())), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-D", type=int, default=18)
    parser.add_argument("--trials", type=int, default=1000)
    parser.add_argument("--seed", type=int, default=738291)
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    regressions()
    audit("exhaustive", (ds for D in range(5, args.max_D + 1) for ds in profiles(D)))
    audit("seeded", samples(random.Random(args.seed), args.trials))
