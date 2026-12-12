"""Verify the fixed-second-deadline cases in notes/small_minima/minimum_five.md."""

import argparse
from bisect import bisect_right
from fractions import Fraction
from math import ceil, lcm

from check_prefix_subtrees import find_word


def task_count_bound(second):
    limit = Fraction(13, 15)
    spare = Fraction(4, 5) - Fraction(1, second)
    size = 2
    while True:
        shift = 3 * size - 1
        upper = max(shift + 4, ceil(shift * limit / (limit - spare)) - 1)
        if upper < second or spare * upper < 1:
            return size
        spare -= Fraction(1, upper)
        size += 1


def check_size(second, size):
    longest = 3 * size - 3
    unit = lcm(*range(1, longest + 1))
    weight = [0] + [unit // d for d in range(1, longest + 1)]

    def suffix_fits(low, high, start, floor, spare):
        """Can the periodic theorem schedule this suffix if all its deadlines are >= floor?"""
        shift = 3 * start - 1
        if floor < shift + 5:
            return False
        budget = 13 * unit
        for j in range(start, size):
            a, b = max(low[j], floor), high[j]
            if a > b:
                return True
            # Start at 1/b. Spend the extra reciprocal mass on the steepest
            # chords first. Both endpoint deadlines increase with j.
            cost = weight[b - shift]
            room = weight[a] - weight[b]
            increase = weight[a - shift] - cost
            if spare >= room:
                cost += increase
                spare -= room
            elif spare:
                cost += (spare * increase + room - 1) // room
                spare = 0
            budget -= 15 * cost
            if budget < 0:
                return False
        return True

    low = [5] + [second] * (size - 1)
    high = [5, second] + [size + 2 * i - 3 for i in range(3, size + 1)]
    spare = unit - sum(weight[d] for d in high)
    if spare < 0 or suffix_fits(low, high, 1, second, spare):
        return 0

    # Bound each next deadline by the first value for which its suffix fits.
    for i in range(2, size):
        left, right = low[i], high[i] + 1
        while left < right:
            mid = (left + right) // 2
            if suffix_fits(low, high, i, mid, spare):
                right = mid
            else:
                left = mid + 1
        cap = left - 1
        if cap < low[i]:
            return 0
        for j in range(i, -1, -1):
            if high[j] <= cap:
                break
            spare -= weight[cap] - weight[high[j]]
            high[j] = cap
        if spare < 0:
            return 0

    def check_box(low, high):
        if any(a > b for a, b in zip(low, high)):
            return 1
        cumulative = [0]
        for d in high:
            cumulative.append(cumulative[-1] + weight[d])
        spare = unit - cumulative[-1]
        if spare < 0:
            return 1

        # If deadline i is at most v, the preceding deadlines are also <= v.
        for i in range(2, size):
            left, right = low[i], high[i]
            while left < right:
                v = (left + right) // 2
                j = bisect_right(high, v, 0, i + 1)
                needed = (i + 1 - j) * weight[v] - (cumulative[i + 1] - cumulative[j])
                if needed > spare:
                    left = v + 1
                else:
                    right = v
            low[i] = left
        if any(suffix_fits(low, high, i, low[i], spare) for i in range(1, size)):
            return 1
        if find_word(low):
            return 1

        i = max(range(2, size), key=lambda j: weight[low[j]] - weight[high[j]])
        if low[i] == high[i]:
            if not find_word(low, backtrack=True):
                raise ValueError(f"No schedule for {low}")
            return 1
        mid = 2 * low[i] * high[i] // (low[i] + high[i])
        left_high = [min(b, mid) if j <= i else b for j, b in enumerate(high)]
        right_low = [max(a, mid + 1) if j >= i else a for j, a in enumerate(low)]
        return 1 + check_box(low.copy(), left_high) + check_box(right_low, high)

    return check_box(low, high)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seconds", type=int, nargs="*", metavar="D",
                        help="second deadlines to verify (default: 6 through 23)")
    seconds = parser.parse_args().seconds or range(6, 24)
    for second in seconds:
        if not 6 <= second <= 23:
            parser.error("the finite cases have second deadline between 6 and 23")
        maximum = task_count_bound(second)
        boxes = sum(check_size(second, n) for n in range(second + 2, maximum + 1))
        print(f"D={second}: verified n={second + 2}..{maximum}, {boxes} boxes", flush=True)
