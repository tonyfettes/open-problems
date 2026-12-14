#!/usr/bin/env python3
"""Independent horizon search and tests of critical_horizon.md."""

import argparse
from collections import Counter
from functools import cache
from itertools import permutations


def survives(deadlines, horizon):
    """Test only the required prefix. There may be idle days."""
    @cache
    def search(day, jobs):
        if not jobs:
            return True
        if jobs[0][0] < day:
            return False
        # All still active labels must meet each unavoidable due date.
        due = Counter()
        for next_due, gap, left in jobs:
            for t in range(next_due, min(next_due+left*gap, horizon+1), gap):
                due[t] += 1
        demand = 0
        for t in sorted(due):
            demand += due[t]
            if demand > t-day+1:
                return False
        for i, (nxt, gap, left) in enumerate(jobs):
            if i and jobs[i] == jobs[i-1]:
                continue
            if nxt > day and jobs[0][0] == day:
                break
            rest = jobs[:i] + jobs[i+1:]
            if left > 1 and day+gap <= horizon:
                rest = tuple(sorted(rest + ((day+gap, gap, left-1),)))
            if search(day+1, rest):
                return True
        return jobs[0][0] > day and search(day+1, jobs)

    result = search(1, tuple(sorted((d, d, 3) for d in deadlines if d <= horizon)))
    search.cache_clear()
    return result


def deficit_lists(space, low=1):
    for h in range(low, space):
        yield (h,)
        for rest in deficit_lists(space-h-1, h):
            yield (h,) + rest


def need(hs):
    current = 0
    result = 0
    for h in hs:
        result = max(result, h-current)
        current += h+1
    return result


def neutral_cost(hs):
    return min(need(a)+need(a[::-1]) for a in set(permutations(hs)))


def mountain_cost(hs):
    # Process the non-maximum entries in ascending order. The state
    # stores length and worst initial shortfall on each side.
    states = {(0, 0, 0, 0)}
    for h in sorted(hs)[:-1]:
        future = set()
        for l, u, r, v in states:
            future.add((l+h+1, max(u, h-l), r, v))
            future.add((l, u, r+h+1, max(v, h-r)))
        states = future
    H = max(hs)
    return min(max(u,H-l)+max(v,H-r) for l,u,r,v in states)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=9)
    args = parser.parse_args()
    assert __debug__, "use Python with assertions enabled"
    for n in range(2, args.max_n+1):
        tested = known = 0
        for hs in deficit_lists(n):
            z = n - len(hs) - sum(hs)
            ds = [n-h for h in hs]+[n]*z+[n+1]*sum(hs)
            w = neutral_cost(hs)
            assert w == mountain_cost(hs)
            if max(hs) == 1:
                assert w == 2
            limit = 2*n + max(0, z-w)
            assert not survives(ds, limit+1), (ds, limit+1)
            if z >= w:
                assert survives(ds, limit), (ds, limit)
                known += 1
            tested += 1
        print("n", n, "profiles", tested, "exact horizons", known, flush=True)


if __name__ == "__main__":
    main()
