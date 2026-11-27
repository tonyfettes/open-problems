"""Construct and verify 3-Visits schedules with maximum deadline at most n+1."""
import argparse
from fractions import Fraction
from math import ceil
from random import Random


def two_period_word(deadlines):
    events = []
    for period in sorted(set(deadlines)):
        group = [i for i, d in enumerate(deadlines) if d == period]
        for k in range(1, 3 * len(group) + 1):
            time = Fraction(k * period, len(group))
            events.append((time, period, group[(k - 1) % len(group)]))
    return [i for _, _, i in sorted(events)]


def construct(deadlines):
    """Return task indices in visitation order."""
    n = len(deadlines)
    if any(not 1 <= d <= n + 1 for d in deadlines):
        raise ValueError("deadlines must be positive integers at most n+1")
    if sum(Fraction(1, d) for d in deadlines) > 1:
        raise ValueError("density exceeds one")

    short = sorted((i for i, d in enumerate(deadlines) if d < n),
                   key=deadlines.__getitem__)
    if not short:
        return list(range(n)) * 3
    if len(set(deadlines)) == 2:
        return two_period_word(deadlines)

    longest = [i for i, d in enumerate(deadlines) if d == n + 1]
    neutral = [i for i, d in enumerate(deadlines) if d == n]
    first_short = short[0]
    deferred = longest[0]
    blocks = []
    start = 1
    for job in short:
        size = n - deadlines[job]
        blocks.append(longest[start:start + size])
        start += size
    tail = neutral + longest[start:]
    first = [first_short] + blocks[0] + [first_short]
    second = [deferred, first_short] + blocks[0]
    third = [deferred]
    for i, job in enumerate(short[1:], 1):
        first.extend(blocks[i] + [job])
        second.extend([job] + blocks[i])
        preceding = blocks[i - 1]
        # The job overtakes the last q_i-1 members of this preceding list.
        split = len(preceding) - (len(blocks[i]) - 1)
        third.extend(preceding[:split] + [job] + preceding[split:])
    return first + tail + second + tail + third + blocks[-1] + tail + [deferred]


def check(deadlines):
    word = construct(deadlines)
    assert len(word) == 3 * len(deadlines)
    last = [0] * len(deadlines)
    count = [0] * len(deadlines)
    for day, job in enumerate(word, 1):
        assert 0 <= job < len(deadlines)
        assert day - last[job] <= deadlines[job], (deadlines, job, day)
        last[job] = day
        count[job] += 1
    assert all(visits == 3 for visits in count)


def bounded_instances(n):
    # Enumerate sorted short-deficit multisets. Density gives the exact
    # minimum number of long tasks; every other task then has deadline n.
    def extend(short, minimum_deficit, long_charge):
        minimum_long = ceil(long_charge)
        if len(short) + minimum_long > n:
            return
        for longest in range(minimum_long, n - len(short) + 1):
            yield short + [n] * (n - len(short) - longest) + [n + 1] * longest
        for q in range(minimum_deficit, n):
            new_charge = long_charge + Fraction(q * (n + 1), n - q)
            if len(short) + 1 + ceil(new_charge) > n:
                break
            yield from extend(short + [n - q], q, new_charge)
    yield from extend([], 1, Fraction(0))


def check_examples():
    check([])
    exhaustive = 0
    for n in range(1, 30):
        for deadlines in bounded_instances(n):
            check(deadlines)
            exhaustive += 1

    generated = 0
    rng = Random(42)
    for _ in range(10000):
        n = rng.randint(30, 600)
        short = [n - rng.randint(1, (n + 1) // 20)
                 for _ in range(rng.randint(2, 20))]
        required = ceil(sum(Fraction((n - d) * (n + 1), d) for d in short))
        if len(short) + required <= n:
            num_long = rng.randint(required, n - len(short))
            deadlines = short + [n] * (n - len(short) - num_long) + [n + 1] * num_long
            rng.shuffle(deadlines)
            check(deadlines)
            generated += 1
    print(f"Verified {exhaustive} exhaustive and {generated} larger schedules.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("deadlines", nargs="*", type=int)
    args = parser.parse_args()
    if args.deadlines:
        print(*construct(args.deadlines))
    else:
        check_examples()
