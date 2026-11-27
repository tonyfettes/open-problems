"""Lift a certificate for (3, 4, 6) to schedules with deadlines kd - 1."""

from collections import Counter
from itertools import chain

PATTERNS = {
    3: [(1, 1, 2, 5), (1, 2, 2, 7), (2, 5, 7, 8), (3, 6, 9, 8)],
    4: [(1, 5, 9, 10), (3, 7, 10, 2), (3, 7, 11, 17),
        (4, 8, 9, 9), (4, 8, 11, 10), (4, 8, 12, 8)],
    6: [(5, 10, 10, 9), (6, 12, 18, 19)],
}
COPIES = 28
CAPACITY = 27
MULTIPLICITIES = {3: 1, 4: 2, 6: 1}


def calendar():
    blocks = [[] for _ in range(3 * max(PATTERNS))]
    for d, patterns in PATTERNS.items():
        job = 0
        for a, b, c, count in patterns:
            if not (1 <= a <= d and a <= b <= a + d and b <= c <= b + d):
                raise ValueError((d, a, b, c))
            for _ in range(count):
                for t in (a, b, c):
                    blocks[t - 1].append((d, job))
                job += 1
        if job != COPIES * MULTIPLICITIES[d]:
            raise ValueError((d, job))
    if max(map(len, blocks)) > CAPACITY:
        raise ValueError("overfull block")
    return blocks


def schedule(k):
    """Keep k copies per original job and compact all unused days."""
    if k < 981:
        raise ValueError("the certificate covers k >= 981")
    repeats = (k + COPIES - 1) // COPIES
    for block in calendar():
        for lane in range(repeats):
            for d, base in block:
                job = base + lane * COPIES * MULTIPLICITIES[d]
                if job < k * MULTIPLICITIES[d]:
                    yield d, job


def verify(k):
    counts = Counter()
    last = {}
    for day, task in enumerate(schedule(k), 1):
        d, _ = task
        if day - last.get(task, 0) > k * d - 1:
            raise ValueError((k, task, day))
        last[task] = day
        counts[task] += 1
    if len(counts) != 4 * k or set(counts.values()) != {3}:
        raise ValueError("incorrect task counts")


if __name__ == "__main__":
    # At the start of each block of 28 possible k, rounding up is costliest.
    for k in chain(range(981, 1009), (1009, 1037, 2026)):
        verify(k)
    print("Verified block loads and 31 lifted schedules.")
