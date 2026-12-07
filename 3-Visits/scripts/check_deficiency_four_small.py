"""Certify D-4 common tasks at each width 6 <= D <= 12.

Use a least counterexample with these designated tasks; shorter exceptional
prefixes are feasible by minimality. The minimum-five and six-exception
theorems allow minimum deadline six and at least seven exceptional tasks.
"""

from argparse import ArgumentParser
from bisect import bisect_right
from fractions import Fraction
from math import lcm
from subprocess import PIPE, Popen
from pathlib import Path

from check_prefix_subtrees import find_word, upper, valid


def count_bound(d):
    m = d - 4
    spare = Fraction(4, d)
    k = 0
    while True:
        cap = upper(3 * (m + k) - 1, 1, Fraction(5, 6), spare)
        if cap < 6 or spare * cap < 1:
            return k
        spare -= Fraction(1, cap)
        k += 1


def check_size(d, k, oracle=None, candidate=None):
    """Partition boxes of sorted exceptional deadlines, keeping the D jobs separate."""
    m = d - 4
    n = m + k
    # After prefix m+i, a cyclic suffix has finished its first round by n+2(m+i).
    low = [6] * k
    high = [n + 2 * (m + i) - 1 for i in range(k)]
    unit = lcm(*range(1, max(d, high[-1]) + 1))
    budget = 4 * unit // d
    cost = [0] + [unit // t for t in range(1, high[-1] + 1)]

    def suffix_fits(low, high, i, first, spare):
        shift = 3 * (m + i) - 1
        if first <= shift:
            return False
        remaining = 5 * unit
        for a, b in zip(low[i:], high[i:]):
            a = max(a, first)
            if a > b:
                return True
            # The chord slopes for x/(1-shift*x) decrease in this order.
            base = cost[b - shift]
            room = cost[a] - cost[b]
            increase = cost[a - shift] - base
            if spare >= room:
                base += increase
                spare -= room
            elif spare:
                base += (spare * increase + room - 1) // room
                spare = 0
            remaining -= 6 * base
            if remaining < 0:
                return False
        return True

    spare = budget - sum(cost[t] for t in high)
    if spare < 0:
        return 0
    # If the suffix would fit above a threshold, propagate its strict upper bound.
    for i in range(k):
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
            spare -= cost[cap] - cost[high[j]]
            high[j] = cap
        if spare < 0:
            return 0

    def cover(low, high):
        # Any extra task equal to D invokes the deficiency-three theorem.
        low = [a + (a == d) for a in low]
        high = [b - (b == d) for b in high]
        if any(a > b for a, b in zip(low, high)):
            return 1
        total = [0]
        for t in high:
            total.append(total[-1] + cost[t])
        spare = budget - total[-1]
        if spare < 0:
            return 1
        for i in range(k):
            left, right = low[i], high[i]
            while left < right:
                mid = (left + right) // 2
                j = bisect_right(high, mid, 0, i + 1)
                extra = (i + 1 - j) * cost[mid] - (total[i + 1] - total[j])
                if extra > spare:
                    left = mid + 1
                else:
                    right = mid
            low[i] = left + (left == d)
        if any(a > b for a, b in zip(low, high)):
            return 1
        for i in range(k):
            # Start a cyclic suffix in increasing deadline order. Each start
            # uses its own rank, while return gaps equal the suffix length.
            start = 3 * (m + i)
            if low[i] >= k - i and all(t >= start + rank for rank, t in enumerate(low[i:], 1)):
                return 1
        if any(suffix_fits(low, high, i, low[i], spare) for i in range(k)):
            return 1
        deadlines = sorted([d] * m + low)
        if candidate is not None and candidate(d, tuple(low)):
            return 1
        if oracle is not None:
            oracle.stdin.write(" ".join(map(str, deadlines)) + "\n")
            oracle.stdin.flush()
            answer = oracle.stdout.readline()
            if not answer:
                raise RuntimeError("word generator exited before replying")
            if answer.strip():
                if not valid(deadlines, [int(t) for t in answer.split()]):
                    raise ValueError("invalid word from native generator")
                return 1
        elif find_word(deadlines):
            return 1
        i = max(range(k), key=lambda j: cost[low[j]] - cost[high[j]])
        if low[i] == high[i]:
            if not find_word(deadlines, backtrack=True):
                raise ValueError(f"No schedule for {deadlines}")
            return 1
        mid = 2 * low[i] * high[i] // (low[i] + high[i])
        left_high = [min(t, mid) if j <= i else t for j, t in enumerate(high)]
        right_low = [max(t, mid + 1) if j >= i else t for j, t in enumerate(low)]
        return 1 + cover(low.copy(), left_high) + cover(right_low, high)

    return cover(low, high)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, nargs="*", help="widths to verify (default 6..12)")
    parser.add_argument("--word-helper", type=Path, help="compiled deficiency_four_words.cpp")
    args = parser.parse_args()
    helper = Popen([args.word_helper.resolve()], stdin=PIPE, stdout=PIPE, text=True) if args.word_helper else None
    for d in args.width or range(6, 13):
        if not 6 <= d <= 12:
            parser.error("supported widths are six through twelve")
        k_max = count_bound(d)
        assert k_max == (72, 39, 29, 24, 21, 19, 18)[d - 6]
        counts = [check_size(d, k, helper) for k in range(7, k_max + 1)]
        print(f"D={d}: checked k=7..{k_max}, visited {sum(counts)} box nodes", flush=True)
    if helper:
        helper.stdin.close()
        if helper.wait() != 0:
            raise RuntimeError("word generator failed")
