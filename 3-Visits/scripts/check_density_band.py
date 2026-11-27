"""Exhaustively certify 3-Visits in (17/20, 17001/20000] for short words."""
from math import lcm


def instances(n):
    largest = 3 * n - 3
    scale = lcm(20000, *range(4, largest + 1))
    lo, hi = 17 * (scale // 20), 17001 * (scale // 20000)
    weights = {d: scale // d for d in range(4, largest + 1)}

    def extend(ds, start, demand):
        left = n - len(ds)
        if left == 0:
            if lo < demand <= hi:
                yield ds
            return
        for d in range(start, largest + 1):
            # Remaining deadlines lie in [d, largest].
            if demand + left * weights[d] <= lo:
                break
            new_demand = demand + weights[d]
            if new_demand + (left - 1) * weights[largest] <= hi:
                yield from extend(ds + (d,), d, new_demand)

    yield from extend((), 4, 0)


def earliest_due(ds):
    last = [0] * len(ds)
    jobs = list(range(len(ds))) * 3
    word = []
    for day in range(1, len(jobs) + 1):
        i = min(jobs, key=lambda j: (last[j] + ds[j], j))
        word.append(i)
        last[i] = day
        jobs.remove(i)
    return word


def verify(ds, word):
    assert len(word) == 3 * len(ds)
    for i, d in enumerate(ds):
        visits = [0] + [k for k, j in enumerate(word, 1) if i == j]
        assert len(visits) == 4
        assert max(b-a for a, b in zip(visits, visits[1:])) <= d, (ds, word)


if __name__ == '__main__':
    for n in range(1, 10):
        count = 0
        for ds in instances(n):
            verify(ds, earliest_due(ds))
            count += 1
        print(n, count)
