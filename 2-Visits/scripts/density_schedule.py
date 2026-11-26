"""Construct a 2-Visits schedule for positive integer deadlines of density at most one."""
import argparse
from fractions import Fraction
from math import ceil

from two_visits import canonical_days


def assign_block(rows, jobs, deadlines):
    """Return task IDs in row order. Both inputs arrive in their original sorted order."""
    size = len(rows)
    last = rows[-1]
    if 2 * size <= last:
        return jobs

    density = sum(Fraction(1, deadlines[job]) for job in jobs)
    budget = last * density - size
    chosen = {}
    total_deficit = 0
    for row, job in zip(rows, jobs):
        deficit = last - deadlines[job]
        if density * deficit <= budget:
            break
        total_deficit += deficit
        target = max(row, ceil(total_deficit / budget))
        chosen[target] = job
    remaining = iter(jobs[len(chosen):])
    return [chosen[row] if row in chosen else next(remaining) for row in rows]


def schedule(deadlines):
    """Return the task ID for each day. Raise ValueError for inputs outside the guarantee."""
    deadlines = list(deadlines)
    if any(type(d) is not int or d < 1 for d in deadlines):
        raise ValueError("each deadline must be a positive integer")
    if sum(Fraction(1, d) for d in deadlines) > 1:
        raise ValueError("this construction requires density at most one")
    jobs = sorted(range(len(deadlines)), key=deadlines.__getitem__)
    word = [-1] * (2 * len(jobs))

    # The last two days suffice for a task whose deadline reaches the penultimate day.
    while jobs and deadlines[jobs[-1]] >= 2 * len(jobs) - 1:
        end = 2 * len(jobs)
        job = jobs.pop()
        word[end - 2:end] = [job, job]
    if not jobs:
        return word

    rows, free = canonical_days([deadlines[job] for job in jobs])
    cuts = [i for i in range(1, len(rows)) if rows[i] > rows[i - 1] + 1]
    due = []
    start = 0
    for stop in cuts + [len(rows)]:
        block = rows[start:stop]
        assigned = assign_block(block, jobs[start:stop], deadlines)
        for row, job in zip(block, assigned):
            word[row - 1] = job
            due.append((row + deadlines[job], job))
        start = stop
    for slot, (_, job) in zip(free, sorted(due)):
        word[slot - 1] = job
    return word


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("deadlines", type=int, nargs="+", help="one deadline per task")
    args = parser.parse_args()
    try:
        print(*schedule(args.deadlines))
    except ValueError as error:
        parser.error(str(error))
