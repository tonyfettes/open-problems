"""Construct schedules near n by retiring one job and reserving two later jobs."""

from math import lcm
from random import Random

from check_one_long import one_long_word
from check_upper_deadline import construct as upper_deadline_word
from check_width_packets import packet_schedule, threshold
from verify_theorems import verify_schedule


def size_bound(width):
    return threshold(width+1) + (width+3)*(width+1)


def construct(deadlines):
    n = len(deadlines)
    if not n or any(d < 1 for d in deadlines):
        raise ValueError("positive deadlines and a nonempty instance required")
    common = lcm(*set(deadlines))
    if sum(common//d for d in deadlines) > common:
        raise ValueError("density exceeds one")
    if min(deadlines) >= n:
        return list(range(n))*3
    if max(deadlines) <= n+1:
        return upper_deadline_word(deadlines)
    positive = [i for i, d in enumerate(deadlines) if d > n]
    if len(positive) == 1:
        return one_long_word(deadlines)

    width = max(abs(d-n) for d in deadlines)
    final = max(positive, key=deadlines.__getitem__)
    c2 = next(i for i in positive if i != final)
    others = [i for i, d in enumerate(deadlines) if d >= n and i not in (c2, final)]
    if n <= width+3 or len(others) < width:
        raise ValueError("insufficient jobs for fixed tail")
    c1 = others[0]
    tail = others[1:width] + [final]
    retired = min(range(n), key=deadlines.__getitem__)
    special = set(tail) | {retired, c1, c2}
    core = [i for i in range(n) if i not in special]
    q = len(core)
    effective = [q+deadlines[i]-(n-1) for i in core]
    # Only the changes of rank between its three rows are used.
    bulk = packet_schedule(effective)
    rows = [[core[j] for j in bulk[k*q:(k+1)*q]] + tail for k in range(3)]
    first, second, third = rows
    return ([retired]*3 + first[:-1] + [c1, c2, first[-1]]
            + second + [c1, c2] + third + [c1, c2])


if __name__ == "__main__":
    rng = Random(731)
    tight = rare = mixed = 0
    for width in range(2, 12):
        n = size_bound(width) + (size_bound(width)-width) % 2
        # Unit density and a macroscopic number of both extreme deadlines.
        smaller = (n-width)//2
        ds = [n-width]*smaller + [n+width]*(n-smaller)
        rng.shuffle(ds)
        verify_schedule(3, ds, construct(ds))
        tight += 1

        # Exactly two positive shifts; all the other nonzero shifts can be rare.
        for negative in ([-1], [-width], [-1]*(width-1)):
            ds = [n+1, n+width] + [n+s for s in negative]
            ds += [n]*(n-len(ds))
            rng.shuffle(ds)
            verify_schedule(3, ds, construct(ds))
            rare += 1

        # Every offset in [-width,width] is present.
        offsets = list(range(-width, width+1))*max(1, n//(4*width+2))
        offsets += [width]*(n-len(offsets))
        rng.shuffle(offsets)
        ds = [n+s for s in offsets]
        verify_schedule(3, ds, construct(ds))
        mixed += 1
    # The previous theorems resolve the other two guard-count branches.
    for ds in ([8]*8, [8, 9, 9, 9, 9, 9, 9, 9, 12],
               [7, 8, 9, 9, 9, 9, 9, 9]):
        verify_schedule(3, ds, construct(ds))
    print(f"Verified {tight} density-one families, {rare} rare-type words, "
          f"{mixed} mixed words, and 3 boundary examples.")
