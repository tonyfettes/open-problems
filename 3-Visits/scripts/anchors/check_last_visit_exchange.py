#!/usr/bin/env python3
"""Replay the exchanges in last_visit_exchange.md on arbitrary partial words."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations
from random import Random


def deadline(dates):
    return max(b - a for a, b in zip((0,) + dates, dates))


def exchange(rows, limit, bounds):
    """Label zero needs one further visit. All dates are one-based."""
    x, y = rows[0]
    total = sum(map(len, rows)) + 1
    assert limit >= 1 and total <= 2 * limit + 2 and deadline(rows[0]) <= limit
    assert all(deadline(r) <= d for r, d in zip(rows, bounds, strict=True))
    who = {t: i for i, row in enumerate(rows) for t in row}
    assert set(who) == set(range(1, total))

    def change(name, new_x, *moves):
        # Each move gives a label, its dropped dates and its gained dates.
        changed = list(rows)
        changed[0] = new_x
        for i, drop, add in moves:
            assert i and set(drop) <= set(changed[i])
            changed[i] = tuple(sorted((set(changed[i]) - set(drop)) | set(add)))
        return name, tuple(changed)

    if total <= y + limit:
        return change("append", (x, y, total))

    if limit == 1:
        assert total == 4 and bounds[who[3]] >= 4
        return change("one day", (1, 2, 3), (who[3], (3,), (4,)))

    def terminal(t):
        return rows[who[t]][-1] == t

    if y == limit + 1:
        assert total == 2 * limit + 2
        a = (total + 2) // 3
        pivot = 2 * a
        for t in range(pivot, total):
            if not terminal(t):
                i = who[t]
                z = rows[i][-1]
                assert total - t <= bounds[i]
                return change("stretch final", (x, y, z), (i, (z,), (total,)))
        if x >= a:
            return change("late start", (x, pivot), (who[pivot], (pivot,), (y,)))

        for i, row in enumerate(rows):
            if row[0] < a or len(row) * bounds[i] < total:
                continue
            f, z = row[0], row[-1]
            if f > y:
                return change("shift final", (x, y, z), (i, (z,), (total,)))
            if len(row) == 1:
                return change("move single", (f, y), (i, (f,), (x,)))
            if len(row) == 2:
                if z < y:
                    return change("early pair", (z, y), (i, (z,), (x,)))
                return change("long pair", (f, pivot),
                              (i, (f,), (y,)), (who[pivot], (pivot,), (x,)))
            j = row[1]
            if j < y:
                return change("early second", (j, pivot),
                              (i, (j,), (y,)), (who[pivot], (pivot,), (x,)))
            assert j < pivot
            if z == pivot:
                return change("use middle", (x, y, j), (i, (j,), (total,)))
            return change("use final", (x, y, z),
                          (i, (j, z), (pivot, total)), (who[pivot], (pivot,), (j,)))
        raise AssertionError("fewer than the required number of tasks")

    assert y <= limit
    for t in range(y + 1, y + limit + 1):
        if terminal(t):
            return change("early terminal", (y, t), (who[t], (t,), (x,)))
    if y == limit:
        assert (limit, x, total) == (2, 1, 6)
        return change("short tail", (1, 3), (who[3], (3,), (2,)))

    seen = set()
    for i in range(y + 1, limit + 1):
        a = who[i]
        if a in seen:
            s, _, z = rows[a]
            if deadline(rows[a]) >= limit:
                return change("long repeat", (y, s), (a, (s,), (x,)))
            return change("short repeat", (i, z), (a, (i, z), (x, y)))
        seen.add(a)

    cut = y + limit
    a = who[limit]
    u = [t for t in rows[a] if t > limit]
    if u[0] <= cut:
        return change("early middle", (x, limit), (a, (limit,), (y,)))
    if len(u) == 1:
        if u[0] <= 2 * limit:
            return change("one return", (limit, u[0]), (a, (limit, u[0]), (x, y)))
        b = who[limit + 1]
        if rows[b][0] == limit + 1 and rows[b][1] <= cut:
            return change("next middle", (x, limit + 1), (b, (limit + 1,), (y,)))
        z = rows[b][-1]
        return change("last return", (limit, z),
                      (a, (limit,), (limit + 1,)), (b, (limit + 1, z), (x, y)))

    # The two returns of a use the one spare tail place.
    assert total == 2 * limit + 2 and limit >= 2 * y + 1
    b = who[limit - 1]
    r, s, t = sorted(u + [rows[b][-1]])
    if rows[b][0] != limit - 1 or len(rows[b]) == 2:
        return change("two returns", (limit, s),
                      (a, rows[a], (limit - 1, r, t)), (b, (limit - 1, rows[b][-1]), (x, y)))
    j = rows[b][1]
    moves = []
    if r == 2 * limit - 1:
        c = who[limit - 2]
        h = rows[c][-1]
        if rows[c][0] != limit - 2 or len(rows[c]) == 2:
            return change("third neighbour", (limit - 2, h), (c, (limit - 2, h), (x, y)))
        moves.append((c, (h,), (r,)))
        r = h
    return change("exchange three" if moves else "exchange two", (limit, s),
                  (a, rows[a], (y, j, t)), (b, rows[b], (x, limit - 1, r)), *moves)


def limits(rows, limit):
    total = sum(map(len, rows)) + 1
    bounds = [limit] + [deadline(r) for r in rows[1:]]
    if total == 2 * limit + 2:
        a = (total + 2) // 3
        # Try the tight limits. Enlarge just enough of the one- or
        # two-visit limits when the extra hypothesis is missing.
        needed = a - 1
        candidates = []
        for i, row in enumerate(rows[1:], 1):
            if bounds[i] < a or bounds[i] * len(row) >= total:
                needed -= 1
            else:
                candidates.append(i)
        for i in candidates[:max(0, needed)]:
            bounds[i] = total if len(rows[i]) == 1 else limit + 1
    return bounds


def verify(rows, limit, events, bounds=None):
    if bounds is None:
        bounds = limits(rows, limit)
    name, result = exchange(rows, limit, bounds)
    events[name] += 1
    assert len(rows) == len(result) and len(result[0]) in (2, 3)
    for i, (before, after) in enumerate(zip(rows, result)):
        assert tuple(sorted(after)) == after
        if i:
            assert len(after) == len(before) <= 3 and deadline(after) <= bounds[i], (name, limit, rows, result)
        else:
            assert deadline(after) <= limit
            assert len(after) == 3 or after[::-1] > before[::-1]
    assert sorted(t for row in result for t in row) == list(range(1, 1 + sum(map(len, result))))
    return result


def partitions(dates):
    """Unlabelled partitions into blocks of one, two or three dates."""
    if not dates:
        yield ()
        return
    for n in range(min(3, len(dates))):
        for rest in combinations(dates[1:], n):
            block = (dates[0],) + rest
            for tail in partitions(tuple(t for t in dates[1:] if t not in rest)):
                yield (block,) + tail


def exhaustive(bound, events):
    # Test one exchange from every word. Every resulting pair is covered
    # again up to renaming. Select one set of admissible limits per word.
    count = 0
    for total in range(3, bound + 1):
        dates = tuple(range(1, total))
        for pair in combinations(dates, 2):
            limit = max((total - 1) // 2, deadline(pair))
            for rest in partitions(tuple(t for t in dates if t not in pair)):
                verify((pair,) + rest, limit, events)
                count += 1
    return count


def sampled(trials, events):
    rng = Random(198501)
    for _ in range(trials):
        limit = rng.randint(2, 120)
        total = 2 * limit + rng.choice((0, 1, 2, 2))
        x = rng.randint(1, limit)
        y = rng.randint(x + 1, min(limit + 1, total - 1))
        dates = [t for t in range(1, total) if t not in (x, y)]
        rng.shuffle(dates)
        rows = [(x, y)]
        while dates:
            k = rng.randint(1, min(3, len(dates)))
            rows.append(tuple(sorted(dates[-k:])))
            del dates[-k:]
        rows = tuple(rows)
        bounds = limits(rows, limit)
        while len(rows[0]) == 2:
            rows = verify(rows, limit, events, bounds)


def feasible(jobs):
    """Independent exact search by subsets of occupied days."""
    total = sum(v for d, v in jobs)
    options = []
    for d, v in jobs:
        options.append([sum(1 << t for t in dates)
                        for dates in combinations(range(1, total + 1), v)
                        if deadline(dates) <= d])
    options.sort(key=len)

    @cache
    def search(i, used):
        return i == len(options) or any(search(i + 1, used | m)
                                        for m in options[i] if not used & m)

    return search(0, 0)


def obstructions(bound):
    tests = [(1, 3, [(3, 1)]), (3, 2, [(2, 2), (3, 2)]),
             (6, 3, [(4, 3), (4, 3), (5, 3), (6, 3)])]
    for d, v, jobs in tests:
        assert feasible([(d, v - 1)] + jobs)
        assert not feasible([(d, v)] + jobs)
    for limit in range(3, bound + 1):
        jobs = [(1, 1), (limit + 3, 1)] + [(limit + 1, 2)] * (limit - 1)
        assert feasible([(limit, 2)] + jobs)
        assert not feasible([(limit, 3)] + jobs)


def local_obstruction():
    # Keep all other dates fixed, enumerate all partitions of the
    # released dates among X and the selected labels.
    rows = ((7, 15, 23), (5, 13, 21), (6, 12, 18), (3, 11, 19),
            (4, 10, 16), (9, 20), (8, 17, 24), (27,), (26,), (25,), (22,), (1,))
    assert sorted((2, 14) + sum(rows, ())) == list(range(1, 28))

    def progress(group, finish):
        dates = tuple(sorted((2, 14) + sum(group, ()) + ((28,) if finish else ())))

        @cache
        def place(i, available):
            if i == len(group):
                return deadline(available) <= 13 and (finish or available[::-1] > (14, 2))
            row = group[i]
            return any(deadline(chosen) <= deadline(row)
                       and place(i + 1, tuple(t for t in available if t not in chosen))
                       for chosen in combinations(available, len(row)))

        return place(0, dates)

    for group in combinations(rows, 2):
        assert not progress(group, False) and not progress(group, True)
    assert progress((rows[1], rows[4], rows[6]), True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--days", type=int, default=10)
    parser.add_argument("--trials", type=int, default=500)
    parser.add_argument("--obstructions", type=int, default=7)
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    events = Counter()
    count = exhaustive(args.days, events)
    print(f"{count} exchanges through {args.days} days")
    sampled(args.trials, events)
    print(f"{args.trials} seeded completions")
    print(dict(sorted(events.items())))
    obstructions(args.obstructions)
    local_obstruction()
    print(f"checked the local obstruction, three failures and the family through L={args.obstructions}")


if __name__ == "__main__":
    main()
