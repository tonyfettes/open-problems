"""Construct a three-round schedule when the bounded offsets have enough total slack."""

from itertools import product
from random import Random


def threshold(width):
    reserve = width * (width + 1) // 2
    leftover = (width - 1) * reserve
    return width**2 + reserve**2 + (2 * width + 1) * leftover + 1


def packet_schedule(deadlines):
    n = len(deadlines)
    offsets = [d - n for d in deadlines]
    width = max(map(abs, offsets), default=0)
    if min(offsets, default=0) >= 0:
        return list(range(n)) * 3
    if sum(offsets) < threshold(width):
        raise ValueError("the sufficient bound does not apply")

    short = [[] for _ in range(width + 1)]
    donor = [[] for _ in range(width + 1)]
    neutral = []
    for job, s in enumerate(offsets):
        if s < 0:
            short[-s].append(job)
        elif s > 0:
            donor[s].append(job)
        else:
            neutral.append(job)

    suffix = []
    reserved = [[] for _ in range(width + 1)]
    reserve = width * (width + 1) // 2
    for s in range(1, width + 1):
        while donor[s] and len(suffix) < width:
            suffix.append(donor[s].pop())
        while donor[s] and len(reserved[s]) < reserve:
            reserved[s].append(donor[s].pop())
    assert len(suffix) == width

    rows = [[], [], []]
    for q in range(1, width + 1):
        for s in range(1, width + 1):
            batches = min(len(short[q]) // s, len(donor[s]) // q)
            if not batches:
                continue
            # In row 3 each short block crosses the preceding donor block.
            previous = [reserved[s].pop() for _ in range(q)]
            rows[0].extend(previous)
            rows[1].extend(previous)
            for _ in range(batches):
                donors = [donor[s].pop() for _ in range(q)]
                shorts = [short[q].pop() for _ in range(s)]
                rows[0].extend(donors + shorts)
                rows[1].extend(shorts + donors)
                rows[2].extend(shorts + previous)
                previous = donors
            rows[2].extend(previous)

    unused = [job for pool in donor for job in pool]
    for q in range(1, width + 1):
        for job in short[q]:
            first = [unused.pop() for _ in range(q)]
            second = [unused.pop() for _ in range(q)]
            rows[0].extend(first + second + [job])
            rows[1].extend(first + [job] + second)
            rows[2].extend([job] + first + second)

    tail = unused + [job for pool in reserved for job in pool] + neutral + suffix
    for row in rows:
        row.extend(tail)
    return rows[0] + rows[1] + rows[2]


def verify(offsets):
    n = len(offsets)
    deadlines = [n + s for s in offsets]
    word = packet_schedule(deadlines)
    assert len(word) == 3 * n
    last = [0] * n
    for start in range(0, 3 * n, n):
        row = word[start:start+n]
        assert sorted(row) == list(range(n))
        for day, job in enumerate(row, start + 1):
            assert 1 <= day - last[job] <= deadlines[job]
            last[job] = day


if __name__ == "__main__":
    rng = Random(2941)
    count = 0
    for width in range(1, 9):
        bound = threshold(width)
        for _ in range(30):
            offsets = [s for s in range(-width, width+1) for _ in range(rng.randrange(51))]
            offsets.extend([-width, width])
            offsets += [1] * max(0, bound - sum(offsets))
            rng.shuffle(offsets)
            verify(offsets)
            count += 1
    # Exactly the W=2 threshold, varying scarce donor types and zero-length runs.
    for counts in product(range(6), repeat=4):
        offsets = [-2, 2]
        for s, copies in zip((-2, -1, 1, 2), counts):
            offsets.extend([s] * copies)
        offsets += [1] * (threshold(2) - sum(offsets))
        verify(offsets)
        count += 1
    print(count, "three-round schedules verified")
