"""Replay all small-width and high-count boundary certificates at deficiency three."""

from fractions import Fraction
from math import lcm

from check_deficiency_two import check_small, quick_word
from check_sparse_harmonic_pumping import seed_word
from verify_theorems import verify_schedule


def cover(d, k):
    """Partition the sorted integer exception vectors into boxes covered by words."""
    m = d - 3
    cap = 3 * (m + k) - 3
    unit = lcm(*range(1, cap + 1), d)
    budget = 3 * unit // d
    cost = [0] + [unit // e for e in range(1, cap + 1)]

    def visit(lower, upper):
        if sum(cost[e] for e in upper) > budget:
            return 0
        tightened = list(lower)
        for i in range(k):
            start, stop = lower[i], upper[i]
            tail_cost = sum(cost[e] for e in upper[i+1:])
            while start < stop:
                mid = (start + stop) // 2
                used = tail_cost + sum(cost[min(mid, e)] for e in upper[:i+1])
                if used <= budget:
                    stop = mid
                else:
                    start = mid + 1
            tightened[i] = start
        lower = tuple(tightened)
        deadlines = [d] * m + list(lower)
        word = quick_word(deadlines)
        if word is None and sum(cost[e] for e in lower) <= budget + unit // d:
            word = seed_word(deadlines)
        if word is not None:
            verify_schedule(3, deadlines, word)
            return 1

        # Split the coordinate with the largest estimated change in density.
        free = [i for i in range(k) if lower[i] < upper[i]]
        assert free, (d, k, lower)
        i = max(free, key=lambda j: Fraction(upper[j] - lower[j], lower[j]**2))
        pivot = (3 * lower[i] + upper[i]) // 4
        left = tuple(min(e, pivot) if j <= i else e for j, e in enumerate(upper))
        right = tuple(max(e, pivot + 1) if j >= i else e for j, e in enumerate(lower))
        return visit(lower, left) + visit(right, upper)

    return visit((1,) * k, (cap,) * k)


def check():
    small = [check_small(d, deficiency=3) for d in range(5, 10)]
    assert small == [(2012, 1740), (6160, 5170), (18956, 14470),
                     (48089, 32789), (104555, 63485)]
    medium = [sum(cover(d, k) for k in range(5, 10)) for d in range(10, 16)]
    pairs = [(d, k) for d in range(10, 55)
             for k in range(10, 10 + 45 // (d - 9))]
    high = sum(cover(d, k) for d, k in pairs)
    assert medium == [56, 44, 47, 43, 57, 64]
    assert (len(pairs), high) == (182, 184)
    print(f"Checked {small} prefix trees, {medium} medium-width words, "
          f"and {high} words for {len(pairs)} high-count pairs.")


if __name__ == "__main__":
    check()
