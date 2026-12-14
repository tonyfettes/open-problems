#!/usr/bin/env python3
"""Check one-unit tightening of a shortest deadline, including ties.

Enumerate compact calendars up to renaming the other labels. For each
calendar try every possible classification of those labels as minimum
or strictly longer, using the smallest legal deadline in each class.
No density filter beyond the multiplicity hypothesis is used.
"""

import argparse
from collections import Counter
from itertools import combinations, product

from hall_exchange_check import deficiency, windows


def tighten(ds, visits):
    """Return triples with one None, all anchor dates, and a branch name."""
    a = ds[0]
    x, y, _ = visits[0]
    v = list(visits)
    anchors = [m for _, m, _ in v]

    def result(triple, anchor, branch):
        v[0] = triple
        anchors[0] = anchor
        return v, tuple(anchors), branch

    if y - x <= a:
        if x <= a:
            return result((x, y, None), y, "omit last")
        return result((None, x, y), x, "omit first")
    if x <= a:
        b = next(i for i in range(x + 1, y) if i not in anchors[1:])
        return result((x, None, y), b, "internal date")
    assert (x, y) == (a + 1, 2 * a + 2)

    for j, (f, m, last) in enumerate(v[1:], 1):
        if ds[j] == a or not a + 2 <= m <= 2 * a:
            continue
        if last < y:
            v[j] = (f, m, y)
            return result((None, x, last), x, "postpone last")
        v[j] = (x, y, last)
        anchors[j] = y
        if f < x:
            return result((f, None, m), x, "replace pair early")
        return result((None, f, m), f, "replace pair late")

    prefix = {t: (i, k) for i in range(1, len(ds))
              for k, t in enumerate(v[i]) if t <= a}
    t = max(t for t, (i, k) in prefix.items() if k or ds[i] > a)
    i, k = prefix[t]
    v[i] = v[i][:k] + (x,) + v[i][k + 1:]
    anchors[i] = v[i][1]
    moves = 0
    # Once a later first visit cannot move, a still later move may
    # jump past it. Scan in increasing order and take the first success.
    for s in range(t + 1, a + 1):
        i, k = prefix[s]
        assert k == 0 and ds[i] == a
        if v[i][1] <= t + a:
            v[i] = (t, *v[i][1:])
            t = s
            moves += 1
    b = next(u for u in range(a + 2, a + t + 1) if u not in anchors[1:])
    return result((t, None, y), b, f"prefix moves {moves}")


def bound(v):
    x, y, z = v
    return max(x, y - x, z - y)


def check(ds, visits):
    a, n = ds[0], len(ds)
    assert 2 <= a < n and min(ds) == a and ds.count(a) <= a - 1
    assert sorted(sum(visits, ())) == list(range(1, 3 * n + 1))
    assert all(bound(v) <= d + (i == 0)
               for i, (v, d) in enumerate(zip(visits, ds)))
    out, ms, name = tighten(ds, visits)
    assert len(set(ms)) == n
    assert all(2 <= m <= min(2 * d, 3 * n - 1) for m, d in zip(ms, ds))
    matched = sum(out, ())
    assert out[0].count(None) == 1
    assert sorted(t for t in matched if t is not None) == [
        t for t in range(1, 3 * n + 1) if t != visits[0][2]]
    for t, (lo, hi) in zip(matched, windows(ds, ms)):
        assert lo <= hi and (t is None or lo <= t <= hi)
    assert deficiency(ds, ms) <= 1
    return name


def partitions(days):
    if not days:
        yield ()
        return
    for b, c in combinations(days[1:], 2):
        rest = tuple(t for t in days[1:] if t != b and t != c)
        for suffix in partitions(rest):
            yield ((days[0], b, c),) + suffix


def exhaustive(n, tight_only=False):
    totals = Counter()
    days = tuple(range(1, 3 * n + 1))
    for a in range(2, n):
        for special in combinations(days, 3):
            if bound(special) > a + 1:
                continue
            if tight_only and special[:2] != (a + 1, 2 * a + 2):
                continue
            for rest in partitions(tuple(t for t in days if t not in special)):
                choices = [(a, a + 1) if h <= a else (h,)
                           for h in map(bound, rest)]
                for others in product(*choices):
                    if others.count(a) <= a - 2:
                        totals[check((a,) + others, (special,) + rest)] += 1
    return totals


def chains(r):
    # A density-one-or-less family forcing r prefix moves in this rule.
    a = r + 2
    end = 3 * (a + 1)
    special = (a + 1, 2 * a + 2, end)
    ordinary = tuple((3 + i, a + 2 + i, 2 * a + i + (i >= 2))
                     for i in range(r))
    used = set(special + sum(ordinary, ()))
    p, q, u, v = [t for t in range(3, end) if t not in used]
    ds = (a,) * (r + 1) + (end, end)
    visits = (special,) + ordinary + ((1, p, u), (2, q, v))
    return ds, visits


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=4)
    parser.add_argument("--tight-only", action="store_true")
    args = parser.parse_args()
    for moves in range(1, 101):
        assert check(*chains(moves)) == f"prefix moves {moves}"
    print("prefix chains 1..100 passed")
    for size in range(3, args.max_n + 1):
        counts = exhaustive(size, args.tight_only)
        print(size, sum(counts.values()), dict(sorted(counts.items())))
