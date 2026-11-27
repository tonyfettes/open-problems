"""Construct and verify density-at-most-one 3-Visits schedules of deadline span four."""

from fractions import Fraction
from itertools import combinations
from math import lcm
from random import Random

from check_upper_deadline import construct as upper_deadline_schedule
from check_upper_deadline import two_period_word
from check_width_four import third_row
from verify_theorems import construct_3visits_dmin_n_minus_1, verify_schedule


UNITS = (1, -1)
TWO_DONORS = (1, 1, -2)
TWO_SHORTS = (2, -1, -1)
DOUBLE_PAIR = (2, 2, -2, -2)
BRIDGES = {
    UNITS: (1, 2, -2, -1),
    TWO_DONORS: (1, 2, -2, 1, -2),
    TWO_SHORTS: (2, -1, 2, -2, -1),
}


def take_cheapest(pools, candidates):
    for s in candidates:
        if pools[s]:
            return pools[s].pop()
    return None


def choose_prefix(pools):
    """Return first/second prefixes, retired/deferred labels, X and suffix."""
    deferred = pools[2].pop()
    helper = None
    if len(pools[-1]) >= 2 or (len(pools[-1]) == 1 and len(pools[0]) >= 3):
        retired = pools[-1].pop()
        first, second = [retired, retired], [retired, deferred]
    else:
        retired = pools[-2].pop()
        helper = take_cheapest(pools, (1, 2))
        if helper is None:
            return None
        first, second = [retired, helper, retired], [retired, deferred, helper]

    suffix = []
    for _ in range(1 if pools[-1] else 2):
        job = take_cheapest(pools, (0, 1, 2))
        if job is None:
            return None
        suffix.append(job)
    return first, second, retired, deferred, helper, suffix


def balance_donors(pools):
    """Keep just enough positive displacement for all remaining negative jobs."""
    debt = 2 * len(pools[-2]) + len(pools[-1])
    if 2 * len(pools[2]) + len(pools[1]) < debt:
        return None
    twos = [pools[2].pop() for _ in range(min(len(pools[2]), debt // 2))]
    debt -= 2 * len(twos)
    ones = [pools[1].pop() for _ in range(min(len(pools[1]), debt))]
    if len(ones) < debt:
        assert debt == len(ones) + 1
        ones.append(pools[2].pop())
    idle = pools[0] + pools[1] + pools[2]
    return {-2: pools[-2], -1: pools[-1], 0: idle, 1: ones, 2: twos}


def tiles(work):
    pairs = min(len(work[-2]), len(work[2]))
    need_two_donors = len(work[-2]) - pairs
    need_two_shorts = len(work[2]) - pairs
    units = len(work[-1]) - 2 * need_two_shorts
    assert units == len(work[1]) - 2 * need_two_donors and units >= 0
    atoms = [UNITS] * units + [TWO_DONORS] * need_two_donors + [TWO_SHORTS] * need_two_shorts
    blocks = [DOUBLE_PAIR] * (pairs // 2)
    double_retirement = False
    if pairs % 2:
        if atoms:
            atom = atoms.pop()
            blocks.append(BRIDGES[atom])
        elif work[0]:
            blocks.append((2, 0, -2))
        else:
            double_retirement = True
    blocks.extend(atoms)
    return blocks, double_retirement


def make_block(work, pattern):
    """Move job at index i to index i+s, where s is its effective offset."""
    jobs = [work[s].pop() for s in pattern]
    target = [i+s for i, s in enumerate(pattern)]
    assert sorted(target) == list(range(len(pattern)))
    order = sorted(range(len(pattern)), key=target.__getitem__)
    after = [jobs[i] for i in order]
    # A contiguous initial part of a negative run, ending at its final -2,
    # crosses the preceding donor after the retirement.
    moves = {}
    start = 0
    for pos, i in enumerate(order):
        if pattern[i] >= 0:
            start = pos + 1
        elif pattern[i] == -2:
            assert pos + 1 - start <= 2
            moves[after[start]] = pos + 1 - start
    return jobs, after, moves


def construct_middle(deadlines):
    """Both offsets -2 and +2 occur. Return None if the prefix budget fails."""
    n = len(deadlines)
    offsets = [d-n for d in deadlines]
    pools = {s: [] for s in range(-2, 3)}
    for i, s in enumerate(offsets):
        pools[s].append(i)
    prefix = choose_prefix(pools)
    if prefix is None:
        return None
    first, second, retired, deferred, helper, suffix = prefix
    work = balance_donors(pools)
    if work is None:
        return None
    patterns, double_retirement = tiles(work)
    if len(suffix) == 1:
        # Only a deadline n-1 can occupy slot n-1 among the remaining short jobs.
        last = next(i for i, pattern in enumerate(patterns) if pattern[-1] == -1)
        patterns.append(patterns.pop(last))

    first_bulk, second_bulk, moves = [], [], {}
    for pattern in patterns:
        before, after, local_moves = make_block(work, pattern)
        first_bulk.extend(before)
        second_bulk.extend(after)
        moves.update(local_moves)

    if double_retirement:
        assert helper is not None and offsets[retired] == -2 and len(suffix) == 2
        f, e = work[-2].pop(), work[2].pop()
        g, c, d = retired, helper, deferred
        a, b = suffix
        return ([g, e, g, g, f] + first_bulk + [a, b]
                + [c, d, f, e, f] + second_bulk + [a, b]
                + [c, d, e] + second_bulk + [a, b, c, d])

    tail = work[0] + suffix
    first.extend(first_bulk + tail)
    second.extend(second_bulk + tail)
    return first + second + third_row(second, retired, deferred, moves)


def construct(deadlines):
    if not deadlines:
        return []
    n = len(deadlines)
    if min(deadlines) <= 0 or max(deadlines)-min(deadlines) > 4:
        raise ValueError("expected positive integer deadlines of span at most four")
    if sum(Fraction(1, d) for d in deadlines) > 1:
        raise ValueError("density exceeds one")
    if min(deadlines) >= n-1:
        order = sorted(range(n), key=deadlines.__getitem__)
        word = construct_3visits_dmin_n_minus_1([deadlines[j] for j in order])
        return [order[j] for j in word]
    if max(deadlines) <= n+1:
        return upper_deadline_schedule(deadlines)
    if len(set(deadlines)) == 2:
        return two_period_word(deadlines)
    word = construct_middle(deadlines)
    if word is None:
        raise AssertionError("the prefix budget failed on a density-at-most-one instance")
    return word


def check_middle(max_n):
    checked = 0
    for n in range(3, max_n + 1):
        ds = tuple(range(n-2, n+3))
        common = lcm(*ds)
        weights = [common // d for d in ds]
        for cuts in combinations(range(n+4), 4):
            ends = (-1, *cuts, n+4)
            counts = [b-a-1 for a, b in zip(ends, ends[1:])]
            if not counts[0] or not counts[4]:
                continue
            if sum(c*w for c, w in zip(counts, weights)) > common:
                continue
            deadlines = [d for d, c in zip(ds, counts) for _ in range(c)]
            verify_schedule(3, deadlines, construct(deadlines))
            checked += 1
    return checked


def check_large():
    rng = Random(2121)
    checked = 0
    for _ in range(1500):
        n = rng.randint(25, 550)
        dividers = sorted(rng.sample(range(n+4), 4))
        bounds = (-1, *dividers, n+4)
        counts = [b-a-1 for a, b in zip(bounds, bounds[1:])]
        # Test close to the density boundary by moving unit steps downwards.
        if sum(Fraction(c, n+i-2) for i, c in enumerate(counts)) > 1:
            continue
        while True:
            choices = [i for i in range(1, 5) if counts[i]]
            i = rng.choice(choices)
            counts[i] -= 1
            counts[i-1] += 1
            if sum(Fraction(c, n+j-2) for j, c in enumerate(counts)) > 1:
                counts[i-1] -= 1
                counts[i] += 1
                break
        deadlines = [n+j-2 for j, c in enumerate(counts) for _ in range(c)]
        rng.shuffle(deadlines)
        verify_schedule(3, deadlines, construct(deadlines))
        checked += 1
    return checked


if __name__ == "__main__":
    print(check_middle(26), "bounded profiles verified")
    print(check_large(), "larger schedules verified")
