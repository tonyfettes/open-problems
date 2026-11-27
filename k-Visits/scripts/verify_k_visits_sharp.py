"""Finite boundary checks for the (3,4,4,M) obstruction."""

from functools import cache


def boundary(k):
    return 2 * k - k % 2


def schedulable(k, deadlines):
    """Try every possible next visit until a deadline expires or all jobs finish."""
    @cache
    def search(remaining, last):
        if not any(remaining):
            return True
        day = k * len(deadlines) - sum(remaining) + 1
        active = [i for i, count in enumerate(remaining) if count]
        for job in active:
            counts = list(remaining)
            dates = list(last)
            if day > dates[job] + deadlines[job]:
                continue
            if any(day >= dates[i] + deadlines[i] for i in active if i != job):
                continue
            counts[job] -= 1
            dates[job] = day if counts[job] else 0
            if search(tuple(counts), tuple(dates)):
                return True
        return False

    result = search((k,) * len(deadlines), (0,) * len(deadlines))
    search.cache_clear()
    return result


def check_construction(k):
    m = k // 2
    prefix = "AABC" * m + "A" if k % 2 else "ABCA" * m
    remaining = k - m
    word = prefix + "X" + "BCX" * remaining + "X" * (k - 1 - remaining)
    deadlines = dict(zip("ABCX", (3, 4, 4, boundary(k) + 1)))
    last = dict.fromkeys(deadlines, 0)
    count = dict.fromkeys(deadlines, 0)
    for day, job in enumerate(word, 1):
        assert 1 <= day - last[job] <= deadlines[job]
        last[job] = day
        count[job] += 1
    assert all(total == k for total in count.values())


if __name__ == "__main__":
    for k in range(2, 20):
        b = boundary(k)
        assert not schedulable(k, (3, 4, 4, b)), k
        assert schedulable(k, (3, 4, 4, b + 1)), k
    for k in range(2, 1252):
        check_construction(k)
    print("Verified both boundary cases for k=2..19 and replayed the construction for k=2..1251.")
