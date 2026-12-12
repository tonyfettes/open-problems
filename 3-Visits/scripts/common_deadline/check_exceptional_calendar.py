"""Independent exhaustive-word comparison for the compressed FPT search."""

from functools import cache
from itertools import combinations_with_replacement

from exceptional_calendar import solve


@cache
def brute(periods):
    @cache
    def search(counts, last):
        day = 1 + sum(counts)
        if day == 3 * len(periods) + 1:
            return True
        active = [i for i, count in enumerate(counts) if count < 3]
        if any(day > last[i] + periods[i] for i in active):
            return False
        for i in active:
            c, prev = list(counts), list(last)
            c[i] += 1
            prev[i] = day
            if search(tuple(c), tuple(prev)):
                return True
        return False
    empty = (0,) * len(periods)
    return search(empty, empty)


def replay(witness, d, m, extra):
    """Check the ranges and every explicit visit even for astronomically large d."""
    assert witness.period == d
    pins = witness.pinned_ranges
    assert all(1 <= a <= b <= d for a, b in pins)
    assert all(end < start for (_, end), (start, _) in zip(pins, pins[1:]))
    fixed = sum(b - a + 1 for a, b in pins)
    assert fixed <= m
    assert len(witness.triples) == m - fixed + len(extra)
    used = set()
    for i, (a, b, c) in enumerate(witness.triples):
        limit = d if i < m - fixed else extra[i - m + fixed]
        assert 0 < a < b < c and max(a, b-a, c-b) <= limit
        for t in (a, b, c):
            assert t not in used
            used.add(t)
            p = (t - 1) % d + 1
            assert t > 3 * d or all(not (lo <= p <= hi) for lo, hi in pins)


def check():
    cases = 0
    positive = 0
    for d in range(1, 7):
        for m in range(0, min(d+1, 3) + 1):
            for k in range(0, min(3, 5-m) + 1):
                for extra in combinations_with_replacement(range(1, 9), k):
                    got = solve(d, m, extra)
                    expected = brute(tuple(sorted((d,) * m + extra)))
                    assert (got is not None) == expected, (d, m, extra, expected)
                    if got is not None:
                        replay(got, d, m, extra)
                        positive += 1
                    cases += 1
    d = 10 ** 150 + 37
    for m, extra in [
        (d, (3*d+1, 3*d+2)),
        (d-1, (2*d, 2*d)),
        (d-2, (3*d, d+3)),
        (d//2, (3, 5, 8)),
        (0, ()),
    ]:
        got = solve(d, m, extra)
        assert got is not None
        replay(got, d, m, extra)
    assert solve(d, d, (3*d,)) is None
    assert solve(d, d//2, (2, 3, 4)) is None
    print(f"Matched exhaustive words on {cases} instances ({positive} feasible),"
          " and verified seven 151-digit-period cases.")


if __name__ == "__main__":
    check()
