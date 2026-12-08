"""Check translated lattice windows and finite fast and slow three-visit calendars."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import floor

from check_fixed_slow_carry import first_dates
from check_single_band_carries import carry_columns
from check_sparse_slow_pair import check_days


def lattice_dates(rates, seed):
    """Keep actual positive dates strictly inside the three rows."""
    assert 0 < seed < 1 and list(rates) == sorted(rates, reverse=True)
    dates = []
    for rate in rates:
        assert 0 < rate < 1
        seed = (seed + rate) % 1
        dates.append([min(day, F(3)) for day in first_dates(rate, seed)])
    return dates


def window_samples(dates, extra_cuts=()):
    """Count both windows at every discontinuity and inside every interval."""
    interior = [day for row in dates for day in row if day < 3]
    cuts = sorted({F(0), F(1), *extra_cuts, *(day % 1 for day in interior)})
    for left, right in zip(cuts, cuts[1:]):
        for phase, width in ((left, F(0)), ((left + right) / 2, right - left)):
            first = sum(phase < day <= phase + 1 for day in interior)
            second = sum(phase + 1 < day <= phase + 2 for day in interior)
            yield phase, width, first, second


def check_translated_weights(weights):
    total = sum(weights)
    margin = min(F(1, 100), (floor(total) + 1 - total) / (2 * total),
                 (1 - weights[0]) / (2 * weights[0]))
    rates = [w * (1 + margin) for w in weights]
    sigma = sum(rates)
    k = floor(sigma)
    v = 1 - (sigma - k)
    assert 0 < v < 1 and k == floor(total)
    # Shift the first threshold to the right while the seed stays below v.
    shift = min(1 - v, v * (1 - rates[0]) / rates[0]) / 2
    threshold = v + shift
    seed = rates[0] * threshold
    assert 0 < shift and seed < v
    dates = lattice_dates(rates, seed)
    count = 0
    for phase, _, first, second in window_samples(dates, [threshold]):
        bound = k + (phase >= threshold)
        assert first <= bound and second <= bound + 1, (weights, phase)
        count += 1
    return count


def integer_calendar(weights, guards, guard_dates, seed, scale=6000, *,
                     shifted=(), delay=F(0), early=False):
    """All ordinary deadlines equal scale. Replay every visit, including ties."""
    weight = sum(weights)
    assert weight.denominator == 1 and len(guards) == len(set(guards))
    k = int(weight)
    ordinary_count = scale - k
    ordinary = [("ordinary", i) for i in range(ordinary_count - 1)]
    other = [i for i in range(len(weights)) if i not in guards]
    rates = [weights[i] * F(1001, 1000) for i in other]
    dates = dict(zip(guards, guard_dates, strict=True))
    for i, stream in zip(other, lattice_dates(rates, seed), strict=True):
        dates[i] = [min(day + delay, F(3)) for day in stream] if i in shifted else stream
    assert set(dates) == set(range(len(weights)))
    for i, (a, b, c) in dates.items():
        assert 0 < a <= b <= c <= 3
        assert max(a, b - a, c - b) < 1 / weights[i]

    # AA, first row, A, second row, third row has ordinary gaps m,m-1.
    # Retiring A on the first three days instead gives gaps m-1,m-1.
    charge = F(0)
    for phase, width, first, second in window_samples(dates.values()):
        if phase == 0:
            assert first <= k - 1 - int(early)
        surcharge = max(first - int(early), second - 1)
        assert surcharge <= k, (weights, phase, surcharge)
        charge += width * surcharge
    assert charge < k, (weights, charge)

    inserted = defaultdict(list)
    tail = []
    for i, visits in dates.items():
        label = ("slow", i)
        for day in visits:
            if day == 3:
                tail.append(label)
            else:
                row = floor(day)
                rank = 1 + floor((day - row) * len(ordinary))
                inserted[row, rank].append(label)
    days = []
    headers = (["A"] * 3, [], []) if early else (["A", "A"], ["A"], [])
    for row, before in enumerate(headers):
        days.extend(before)
        for rank, label in enumerate(ordinary, 1):
            days.extend(inserted.pop((row, rank), ()))
            days.append(label)
    days.extend(tail)
    assert not inserted

    deadlines = {label: scale for label in [*ordinary, "A"]}
    for i, w in enumerate(weights):
        assert (scale / w).denominator == 1
        deadlines["slow", i] = int(scale / w)
    assert sum(F(n, d) for d, n in Counter(deadlines.values()).items()) == 1
    check_days(days, deadlines)
    return len(days)


def replay_integer_calendars():
    # One shortest slow period. Its guard starts in the second row.
    weights = [F(2, 3), F(1, 2), F(5, 12), F(5, 12)]
    dates = [[F(5, 4), F(9, 4), F(3)]]
    seed = (weights[1] * F(1001, 1000) + weights[0]) / 2
    lengths = [integer_calendar(weights, [0], dates, seed)]

    # Nonempty remainder after primitive-group removal. Shift the full
    # residual block tied with the guard, including its first positive date.
    weights = [F(3, 4)] * 3 + [F(3, 8)] * 2
    other = weights[1:]
    total = sum(other) * F(1001, 1000)
    seed = 1 - (total - floor(total)) - F(1, 1000)
    delay = F(1, 50)
    u = F(1, 5)
    first_cut = seed / (weights[0] * F(1001, 1000))
    assert first_cut < 1 < first_cut + delay
    lengths.append(integer_calendar(weights, [0], [[1 + u, 2 + u, F(3)]], seed,
                                    shifted=[1, 2], delay=delay))

    # Two equal shortest slow periods in (3/2,2); guard 0 skips row two.
    for weights in ([F(3, 5)] * 5,
                    [F(5, 8), F(5, 8), F(1, 2), F(1, 2), F(3, 8), F(3, 8)]):
        s = 1 / weights[0] - 1
        x = (3 * (1 - s) + s) / 4
        u = ((1 - s) + 3 * s) / 4
        y = (x + s - 1) / 2
        dates = [[x, 2 + y, F(3)], [1 + u, F(3), F(3)]]
        total = sum(weights[2:]) * F(1001, 1000)
        seed = (1 - (total - floor(total))) / 3
        lengths.append(integer_calendar(weights, [0, 1], dates, seed))

    # Minimum ratio two with a slower companion. The last case has K=1.
    for weights in ([F(1, 2)] * 3 + [F(1, 4)] * 2,
                    [F(1, 2), F(1, 4), F(1, 4)]):
        other = weights[1:-1]
        total = sum(other) * F(1001, 1000)
        v = 1 - (total - floor(total))
        seed = (other[0] * F(1001, 1000) + v) / 2
        u, y = F(1, 30), F(1, 15)
        dates = [[2 + y, F(3), F(3)], [1 + u, F(3), F(3)]]
        lengths.append(integer_calendar(weights, [len(weights) - 1, 0], dates, seed))
    # A complete primitive group: two guards and three labels on a common
    # grid. Finishing A in the first three days shortens both ordinary gaps.
    weights = [F(3, 5)] * 5
    dates = [[F(11, 10), F(11, 5), F(3)], [F(13, 10), F(12, 5), F(3)]]
    rate = 3 * weights[0] * F(1001, 1000)
    for i in range(3):
        dates.append([min((3 * j + i + F(9, 10)) / rate, F(3)) for j in range(3)])
    lengths.append(integer_calendar(weights, range(5), dates, F(1, 2), early=True))
    return lengths


def replay_mixed_integer(fast, weights, scale=6000):
    """Use the left fast seed, its moved third date and the last slow guard."""
    k = sum(weights)
    j = sum(1 / ratio for ratio in fast)
    assert k.denominator == j.denominator == 1
    # All genuine ordinary tasks have the same deadline at exact density one.
    h = scale - int(k)
    width = h - 1
    seed = int((1 - fast[0] - F(1, 50)) * h)
    last_root = int(F(24, 25) * h)
    periods = [int(scale * ratio) for ratio in fast[1:]] + [scale] * 2
    cols, starts, carries, ex = carry_columns(h, periods, seed)
    assert sum(carries) == j
    omitted = {(1, starts[-1]), (2, starts[-1]), (2, starts[-2])}
    events = defaultdict(list)
    tail = []
    rates = [w * F(1001, 1000) for w in weights[1:]]
    sigma = sum(rates)
    v = 1 - (sigma % 1)
    a = v - F(1, 500)
    assert v * rates[0] < a < v and a / rates[0] > F(starts[-1], width)
    deadlines = {i: d for i, d in enumerate(periods)}
    deadlines["root"] = int(scale * fast[0])
    deadlines["guard"] = int(scale / weights[0])
    for i, (rate, weight) in enumerate(zip(rates, weights[1:])):
        a = (a + rate) % 1
        label = ("slow", i)
        assert (scale / weight).denominator == 1
        deadlines[label] = int(scale / weight)
        for date in first_dates(rate, a):
            if date >= 3:
                tail.append(label)
            else:
                row = floor(date)
                rank = 1 + floor((date % 1) * width)
                events[row, rank].append(label)
    days = ["root"]
    for row in range(3):
        for rank in range(1, width + 1):
            days.extend(events.pop((row, rank), ()))
            if rank == seed:
                if row == 0:
                    days.append("root")
                else:
                    days.append(ex.pop((row, "first seed"), None))
            if rank == last_root:
                if row == 0:
                    days.append("root")
                elif row == 1:
                    days.append(ex.pop((row, "second seed"), None))
            if (row, rank) in omitted:
                continue
            if rank in cols:
                days.append(ex.pop((row, rank), None))
            elif rank == width:
                days.append("guard")
            else:
                label = ("ordinary", rank)
                deadlines[label] = scale
                days.append(label)
    days.extend(tail)
    assert not events and not ex
    assert sum(F(n, d) for d, n in Counter(deadlines.values()).items()) == 1
    check_days(days, deadlines)
    return len(days)


if __name__ == "__main__":
    choices = [F(1, 4), F(2, 5), F(1, 2), F(3, 5), F(2, 3), F(9, 10)]
    profiles = samples = 0
    for size in range(1, 6):
        for weights in combinations_with_replacement(choices, size):
            samples += check_translated_weights(weights[::-1])
            profiles += 1
    lengths = replay_integer_calendars()
    fast_groups = [[F(1, 2)], [F(2, 3)] * 2, [F(3, 4)] * 3,
                   [F(1, 2)] * 2 + [F(3, 4)] * 3,
                   [F(2, 3)] * 4 + [F(4, 5)] * 4]
    slow_groups = [[F(1, 2)] * 2, [F(3, 4)] * 2 + [F(1, 2)], [F(3, 5)] * 5]
    lengths.extend(replay_mixed_integer(fast, weights)
                   for fast in fast_groups for weights in slow_groups)
    print(f"Verified {profiles} translated lattices at {samples} phase samples "
          f"and {len(lengths)} physical and compacted unit-density calendars "
          f"({sum(lengths)} physical days).")
