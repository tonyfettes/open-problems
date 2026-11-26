"""Independently build and verify the proportional occupancy bounds for consecutive blocks."""
import argparse
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import ceil

from two_visits import valid


@lru_cache(maxsize=65536)
def checked_block(deadlines):
    size = len(deadlines)
    last = deadlines[-1]
    rows = list(range(last-size+1, last+1))
    assert all(p <= d for p, d in zip(rows, deadlines))
    density = sum(Fraction(1, d) for d in deadlines)
    assert density <= 1
    thick = 2*size > last
    assigned = {}
    if thick:
        budget = last*density-size
        work = 0
        for job, d in enumerate(deadlines):
            length = last-d
            if density*length <= budget:
                break
            work += length
            p = max(rows[job], ceil(work/budget))
            assert p in rows and p not in assigned and p <= d
            assigned[p] = job
    unassigned = iter(range(len(assigned), size))
    for p in rows:
        if p not in assigned:
            assigned[p] = next(unassigned)
    assert set(assigned.values()) == set(range(size))
    assert all(p <= deadlines[job] for p, job in assigned.items())
    ends = sorted(p+deadlines[job] for p, job in assigned.items())
    # Counts can only rise at these dates. Check every jump, using exact arithmetic.
    for day in set(rows+ends):
        used = bisect_right(rows, day)+bisect_right(ends, day)
        wanted = density*day
        limit = ceil(wanted) if thick else wanted.numerator//wanted.denominator
        assert used <= limit, (deadlines, day, used, limit, assigned)
    return tuple(assigned[p] for p in rows)


def checked_schedule(deadlines):
    # Keep the surviving jobs in sorted order while peeling the longest tail.
    size = len(deadlines)
    while size and deadlines[size-1] >= 2*size-1:
        size -= 1
    word = [-1]*(2*len(deadlines))
    for job in range(size, len(deadlines)):
        word[2*job:2*job+2] = [job, job]
    if not size:
        assert valid(deadlines, word)
        return 0
    rows = [0]*size
    right = 2*size+1
    for i in reversed(range(size)):
        right = min(right-1, deadlines[i])
        rows[i] = right
    assert rows[0] >= 1
    slots = sorted(set(range(1, 2*size+1))-set(rows))
    split = [0]+[i for i in range(1, size) if rows[i] != rows[i-1]+1]+[size]
    cutoffs = []
    for left, right in zip(split, split[1:]):
        periods = deadlines[left:right]
        assert periods[-1] == rows[right-1]
        order = checked_block(periods)
        for p, local_job in zip(rows[left:right], order):
            job = left+local_job
            cutoffs.append((p+deadlines[job], job))
            word[p-1] = job
    for t, (cutoff, job) in zip(slots, sorted(cutoffs)):
        assert t <= cutoff
        word[t-1] = job
    assert valid(deadlines, word)
    return len(split)-1


def check_all_blocks(limit):
    kinds = Counter()
    for last in range(1, limit+1):
        weights = [0]+[Fraction(1, d) for d in range(1, last+1)]
        for size in range(1, last+1):
            for head in combinations_with_replacement(range(last-size+1, last+1), size-1):
                ds = head+(last,)
                if not all(d >= last-size+i for i, d in enumerate(ds, 1)):
                    continue
                if sum(weights[d] for d in ds) > 1:
                    continue
                checked_block(ds)
                kinds[2*size > last] += 1
    return kinds


def check_all_inputs(limit, solver=None):
    counts = Counter()
    for n in range(1, limit+1):
        # Include deadlines at and beyond the peeling boundary.
        weights = [0]+[Fraction(1, d) for d in range(1, 2*n+2)]
        for ds in combinations_with_replacement(range(1, 2*n+2), n):
            if sum(weights[d] for d in ds) <= 1:
                counts[checked_schedule(ds)] += 1
                if solver is not None:
                    # Rotate the task IDs so sorted output alone cannot pass this check.
                    jobs = ds[1:]+ds[:1]
                    assert valid(jobs, solver(jobs)), jobs
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", action="store_true",
                        help="also run the public density_schedule.schedule entry point")
    args = parser.parse_args()
    solver = None
    if args.solver:
        from density_schedule import schedule
        solver = schedule
    blocks = check_all_blocks(10)
    print(f"verified every occupancy jump in {blocks[False]} thin and {blocks[True]} thick blocks")
    inputs = check_all_inputs(7, solver)
    print(f"verified {sum(inputs.values())} schedules, including {sum(v for k,v in inputs.items() if k>1)} with multiple surviving blocks")
    for periods, counts in [((6, 9), (2, 6)),
                            ((16, 20, 21, 22, 23), (4, 4, 4, 4, 4)),
                            ((34, 36, 40, 42), (17, 3, 10, 7)),
                            ((68, 69, 71, 72, 85), (10, 2, 2, 2, 65)),
                            ((208, 232, 234), (4, 58, 171)),
                            ((970, 979, 981, 990), (97, 89, 218, 581))]:
        ds = tuple(d for d, m in zip(periods, counts) for _ in range(m))
        assert sum(Fraction(1, d) for d in ds) <= 1
        checked_schedule(ds)
        if solver is not None:
            assert valid(ds, solver(ds))
    print("verified the 8-, 20-, 37-, 81-, 233- and 985-task examples")
    jobs = tuple(last-(size-i+1)//2 for last, size in [(20, 1), (80, 25), (175, 90)]
                 for i in range(1, size+1))
    assert sum(Fraction(1, d) for d in jobs) <= 1
    assert checked_schedule(jobs) == 3
    if solver is not None:
        assert valid(jobs, solver(jobs))
    ds = (4, 5, 5, 5)
    ends = [p+ds[i] for p, i in zip(range(2, 6), checked_block(ds))]
    assert 4+sum(u <= 8 for u in ends) == 7 > 8*Fraction(17, 20)
    print("verified a 116-task three-block schedule and a thick block using the ceiling")
