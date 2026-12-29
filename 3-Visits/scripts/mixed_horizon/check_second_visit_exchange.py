#!/usr/bin/env python3
"""Check the second-visit exchange and replay all three restoration rules."""

import argparse
from collections import Counter
from itertools import combinations_with_replacement
from random import Random

from check_last_visit_exchange import deadline, exchange, feasible, partitions


def second(rows, limit, events):
    """Give task zero a second date. All limits except its own can stay tight."""
    x, = rows[0]
    total = sum(map(len, rows)) + 1
    assert x <= limit and total <= (3 * limit + 1) // 2
    result = list(rows)
    if x + limit >= total:
        events["append"] += 1
        result[0] = (x, total)
        return tuple(result)
    k = total - 1 - limit
    h, a = min((row[-1], i) for i, row in enumerate(rows) if row[-1] > k)
    if h <= limit:
        events["early terminal"] += 1
        result[0] = (h, total)
        result[a] = tuple(sorted((x,) + rows[a][:-1]))
        return tuple(result)
    cut = (h - 1) // 2
    assert x <= cut and limit - cut > total - h
    for b, row in enumerate(rows):
        if len(row) != 3:
            continue
        f, g, z = row
        if cut < f < g <= limit:
            assert h <= z and h - f <= f
            result[0] = (g, total)
            if a == b:
                events["same label"] += 1
                result[b] = (x, f, h)
            else:
                events["two labels"] += 1
                result[b] = (f, h, z)
                result[a] = tuple(sorted((x,) + rows[a][:-1]))
            return tuple(result)
    raise AssertionError("no repeated label")


def audit(rows, limits, counts):
    """Check all dates, including the first waits, with no exchange assumptions."""
    assert tuple(map(len, rows)) == tuple(counts)
    assert sorted(t for row in rows for t in row) == list(range(1, sum(counts) + 1))
    for d, row in zip(limits, rows, strict=True):
        p = 0
        for t in row:
            assert 0 < t - p <= d
            p = t


def exhaustive(bound, events):
    words = tests = 0
    for total in range(2, bound + 1):
        for x in range(1, total):
            dates = tuple(t for t in range(1, total) if t != x)
            for rest in partitions(dates):
                rows = ((x,),) + rest
                other_limits = tuple(map(deadline, rest))
                counts = (2,) + tuple(map(len, rest))
                words += 1
                for limit in range(max(x, (2 * total + 1) // 3), total):
                    audit(second(rows, limit, events), (limit,) + other_limits, counts)
                    tests += 1
    return words, tests


def core(ds):
    jobs = sorted((cap, i, j) for i, d in enumerate(ds)
                  for j, cap in enumerate((d, (3 * d + 1) // 2, 2 * d + 1), 1))
    size = max((i for i, (cap, _, _) in enumerate(jobs, 1) if cap < i), default=0)
    counts = [0] * len(ds)
    for _, i, j in jobs[:size]:
        counts[i] = j
    # Independently iterate the count function from 3n.
    t = 3 * len(ds)
    while True:
        nxt = sum((d < t) + (3 * d <= 2 * t - 2) + (2 * d <= t - 2) for d in ds)
        if t == nxt:
            break
        assert nxt < t
        t = nxt
    assert sum(counts) == t == size
    return counts, jobs[size:]


def restore(ds, rows, tail, events):
    rows = list(rows)
    counts = list(map(len, rows))
    audit(rows, ds, counts)
    for cap, i, j in tail:
        total = sum(counts) + 1
        assert total <= cap and j == counts[i] + 1
        if j == 1:
            rows[i] = (total,)
        else:
            indices = [i] + [b for b, row in enumerate(rows) if row and b != i]
            other = tuple(rows[b] for b in indices)
            limits = [ds[b] for b in indices]
            if j == 2:
                other = second(other, ds[i], events)
            else:
                while len(other[0]) < 3:
                    prev = other[0]
                    _, other = exchange(other, ds[i], limits)
                    assert len(other[0]) == 3 or other[0][::-1] > prev[::-1]
            for b, row in zip(indices, other, strict=True):
                rows[b] = row
        counts[i] += 1
        audit(rows, ds, counts)
    assert counts == [3] * len(ds)


def mixed(bound, events):
    cases = Counter()
    for n in range(1, bound + 1):
        for ds in combinations_with_replacement(range(1, 3 * n + 1), n):
            counts, tail = core(ds)
            # Compare by independent subset search, including instances above one.
            full = feasible([(d, 3) for d in ds])
            short = feasible([(d, v) for d, v in zip(ds, counts) if v])
            assert full == short
            cases["total"] += 1
            if not tail:
                cases["unchanged"] += 1
            elif full:
                cases["feasible and shortened"] += 1
            else:
                cases["infeasible and shortened"] += 1
    ds = [8] * 5 + [11, 11, 17, 17, 50]
    counts, tail = core(ds)
    assert counts == [3] * 5 + [2, 2, 1, 1, 0]
    rows = [(i, i + 7, i + 14) for i in range(3, 8)]
    rows += [(8, 15), (9, 16), (1,), (2,), ()]
    restore(ds, rows, tail, events)
    return cases


def random_tail(trials, events):
    rng = Random(663127)
    sizes = Counter()
    for _ in range(trials):
        n = rng.randint(1, 35)
        ds = sorted(rng.randint(max(1, n // 2), 4 * n) for _ in range(n))
        # Construct one legal word first. Raise deadlines only where necessary.
        word = list(range(n)) * 3
        if rng.randrange(3) == 0:
            rng.shuffle(word)
        else:
            # A dense initial group gives examples where the iteration
            # stops strictly between zero and the full length.
            dense = rng.randint((2 * n + 2) // 3, n)
            ds[:dense] = [n] * dense
            rng.shuffle(ds)
            for _ in range(n // 2):
                i = rng.randrange(len(word) - 1)
                word[i], word[i + 1] = word[i + 1], word[i]
        dates = [[] for _ in ds]
        for t, i in enumerate(word, 1):
            dates[i].append(t)
        ds = [max(d, deadline(tuple(row))) for d, row in zip(ds, dates)]
        counts, tail = core(ds)
        sizes["empty" if not sum(counts) else "proper" if tail else "unchanged"] += 1
        rows = [[] for _ in ds]
        t = 0
        for i in word:
            if len(rows[i]) < counts[i]:
                t += 1
                rows[i].append(t)
        restore(ds, tuple(map(tuple, rows)), tail, events)
    return sizes


def obstructions(bound):
    for limit in range(3, bound + 1):
        k = limit // 2
        jobs = [(k, 3)] * (k - 1)
        if limit % 2 == 0:
            jobs += [(k + 1, 2)]
        else:
            jobs += [(2 * k, 2), (2 * k + 1, 2)]
        assert sum(v for _, v in jobs) + 2 == (3 * limit + 1) // 2 + 1
        assert feasible([(limit, 1)] + jobs)
        assert not feasible([(limit, 2)] + jobs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--days", type=int, default=9)
    parser.add_argument("--profiles", type=int, default=3)
    parser.add_argument("--trials", type=int, default=64)
    parser.add_argument("--obstructions", type=int, default=8)
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    events = Counter()
    words, tests = exhaustive(args.days, events)
    print(f"{words} words, {tests} exchanges through {args.days} days", dict(events), flush=True)
    print("profiles", dict(mixed(args.profiles, events)), flush=True)
    print("seeded restoration", dict(random_tail(args.trials, events)), flush=True)
    obstructions(args.obstructions)
    print(f"checked obstructions for 3 <= L <= {args.obstructions}")


if __name__ == "__main__":
    main()
