#!/usr/bin/env python3
"""Cross-check the terminal and one-exception rules against actual continuations."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement
from random import Random

from check_future_demand import future, slack, verify_schedule


def advance(state, i):
    # Each unfinished task has a remaining count, next due date and gap.
    r, _, d = state[i]
    result = {j: (k, e-1, gap) for j, (k, e, gap) in state.items() if i != j}
    if r > 1:
        result[i] = (r-1, d, d)
    return result


def ranks(state):
    return sorted(state, key=lambda j: state[j][1])


def stable(state):
    order = ranks(state)
    assert all(r == 1 or d >= len(state) for r, _, d in state.values())
    if any(state[i][1] < p for p, i in enumerate(order, 1)):
        return None
    return [i for k in range(3) for i in order if state[i][0] > k]


def one_exception(state, x, counts):
    b = len(state)
    rx, due, dx = state[x]
    assert (rx, dx) == (2, b-1) and 1 <= due <= b-1
    assert all(i == x or r == 1 or d >= b for i, (r, _, d) in state.items())
    order = ranks(state)
    if any(state[i][1] < p for p, i in enumerate(order, 1)):
        counts["rank failure"] += 1
        return None
    tight = [p for p, i in enumerate(order, 1) if state[i][1] == p] + [b]
    q = max([0] + [p for p in tight if p < due])
    k = min(p for p in tight if p >= due)
    early = order[:q]
    rest = [j for j in order[q:] if j != x]
    room = [i for i in early if state[i][0] == 1 or sum(state[i][1:]) > b+q]
    if room:
        counts["early"] += 1
        i = room[0]
        early.remove(i)
        early.insert(state[i][1]-1, i)
        prefix = early + [x] + rest + [j for j in early if j != i and state[j][0] > 1] + [x]
    elif state[order[-1]][1] > b+q:
        counts["late"] += 1
        y = rest.pop()
        prefix = early + [x] + rest + early + [x, y]
    else:
        good = [j for j in rest if min(b, state[j][1]) <= k and
                (state[j][0] == 1 or state[j][2] > b)]
        if due == q+1 or not good:
            counts["obstruction"] += 1
            return None
        counts["middle"] += 1
        i = good[0]
        rest.remove(i)
        before = min(state[i][1], due-1)-q-1
        a = early + rest[:before]
        prefix = a + [i, x] + rest[before:] + [j for j in a if state[j][0] > 1] + [x]
    for j in prefix:
        assert state[j][1] > 0
        state = advance(state, j)
    return prefix + stable(state)


def obstruction(state):
    b = len(state)
    return (b >= 3 and all(2 <= e <= b for _, e, _ in state.values()) and
            (2, 2, b-1) in state.values() and
            any(r >= 2 and e == 2 and d == b for r, e, d in state.values()))


def terminal(state, t, counts):
    b = len(state)
    assert t >= 2*b-4
    jobs = [[e+j*d for j in range(r)] for r, e, d in state.values()]
    if slack(jobs) < 0:
        counts["count failure"] += 1
        return None
    short = [i for i, (r, _, d) in state.items() if r >= 2 and d < b]
    if not short:
        counts["stable"] += 1
        return stable(state)
    if t == 2*b-4 and any(e == 1 for _, e, _ in state.values()):
        counts["forced"] += 1
        i = ranks(state)[0]
        suffix = terminal(advance(state, i), t+1, counts)
        assert suffix is not None
        return [i] + suffix
    x, = short
    result = one_exception(state, x, counts)
    assert (result is None) == (t == 2*b-4 and obstruction(state))
    return result


@cache
def feasible(rows):
    # Direct recursion only, with no rank test or terminal rule.
    if not rows:
        return True
    if any(e <= 0 for _, e, _ in rows):
        return False
    state = dict(enumerate(rows))
    return any(feasible(tuple(sorted(advance(state, i).values())))
               for i in state if i == 0 or rows[i] != rows[i-1])


def compare(state, word):
    assert feasible(tuple(sorted(state.values()))) == (word is not None), (state, word)
    if word is not None:
        for j in word:
            assert state[j][1] > 0
            state = advance(state, j)
        assert not state


def exhaustive(bmax):
    counts = Counter()
    for b in range(2, bmax+1):
        # All relative next deadlines. Keep all gap bounds up to b+2.
        types = [(1, e, max(b, e)) for e in range(1, b+3)]
        types += [(r, e, d) for r in (2, 3) for d in range(b, b+3)
                  for e in range(1, d+1)]
        for tail in combinations_with_replacement(types, b-1):
            for x in range(1, b):
                state = dict(enumerate(((2, x, b-1),) + tail))
                compare(state, one_exception(state, 0, counts))
        feasible.cache_clear()
    print("one exception through", bmax, "states", sum(counts.values()), dict(counts))


def prefixes(nmax):
    counts = Counter()
    tested = 0
    for n in range(1, nmax+1):
        seen = set()

        def visit(rows, t):
            nonlocal tested
            key = (rows, t)
            if key in seen or any(e <= 0 for _, e, _ in rows):
                return
            seen.add(key)
            state = dict(enumerate(rows))
            if t >= 2*len(rows)-4:
                compare(state, terminal(state, t, counts))
                tested += 1
            for i in state:
                if i == 0 or rows[i] != rows[i-1]:
                    visit(tuple(sorted(advance(state, i).values())), t+1)

        for ds in combinations_with_replacement(range(1, 2*n+1), n):
            visit(tuple((3, d, d) for d in ds), 0)
        feasible.cache_clear()
    print("reachable through", nmax, "states", tested, dict(counts))


def family(limit):
    for n in range(6, limit+1):
        ds = [n-1, n, n+1, n+1, n+2] + [n]*(n-5)
        assert sum(Fraction(1, d) for d in ds) < 1
        fixed = [1] + list(range(4, n))
        verify_schedule(3, ds, [2, 3, 0]+fixed+[2, 0, 3]+fixed+[0, 2, 3]+fixed)
        bad = list(range(4, n)) + [4, 1, 0, 2, 3] + list(range(5, n))
        jobs = future(ds, bad)
        assert len(bad) == 2*n-4 and slack(jobs) >= 0
        state = {i: (len(group), group[0], ds[i]) for i, group in enumerate(jobs)}
        assert obstruction(state) and terminal(state, len(bad), Counter()) is None
        for i in (0, 1):
            assert slack(future(ds, bad+[i])) < 0
        assert jobs[0][0] == jobs[1][0] == 2
    print("sharpness examples", limit-5)


def trials(limit):
    rng = Random(73054)
    counts = Counter()
    for _ in range(limit):
        b = rng.randint(3, 8)
        state = {0: (2, rng.randint(1, b-1), b-1)}
        for i in range(1, b):
            d = rng.randint(b, 2*b)
            state[i] = (rng.randint(1, 3), rng.randint(1, d), d)
        compare(state, one_exception(state, 0, counts))
        feasible.cache_clear()
    print("random states", limit, dict(counts))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tasks", type=int, default=4)
    parser.add_argument("--exception", type=int, default=4)
    parser.add_argument("--examples", type=int, default=500)
    parser.add_argument("--trials", type=int, default=1000)
    args = parser.parse_args()
    prefixes(args.tasks)
    exhaustive(args.exception)
    family(args.examples)
    trials(args.trials)
