"""Check the slow-task lattice windows and replay finite three-row schedules."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import floor

from check_single_band_carries import carry_columns
from check_sparse_slow_pair import check_days


def lattices(periods):
    rates = [1 / period for period in periods]
    assert rates and all(0 < p < 1 for p in rates)
    assert rates == sorted(rates, reverse=True)
    total = sum(rates)
    k = floor(total)
    cut = 1 - (total - k)
    assert 0 < cut < 1
    phase = rates[0] * cut
    streams = []
    for rate in rates:
        phase = (phase + rate) % 1
        streams.append((rate, phase))
    return k, cut, streams


def first_dates(rate, phase):
    first_index = int(phase == 0)
    return [(n + phase) / rate for n in range(first_index, first_index + 3)]


def check_windows(periods):
    k, cut, streams = lattices(periods)
    breaks = {F(0), F(1), cut}
    for rate, phase in streams:
        for date in first_dates(rate, phase):
            if date < 3:
                breaks.add(date % 1)
    cuts = sorted(breaks)
    samples = cuts[:-1] + [(a + b) / 2 for a, b in zip(cuts, cuts[1:])]
    for t in samples:
        for row in (0, 1):
            s = row + t
            count = sum(floor((s + 1) * p - a) - floor(s * p - a)
                        for p, a in streams)
            assert count <= k + row + (t >= cut), (periods, t, row, count)
    return len(samples)


def replay(scale, horizon, early, slow_ratios):
    """Build a physical calendar and assign the two ordinary deadline classes."""
    q = len(slow_ratios)
    fast_ratios = [F(2, 3)] * 4 + [F(4, 5), F(8, 9)]
    root_ratio = F(2, 5) if early else F(2, 3)
    all_ratios = [root_ratio, *fast_ratios, *slow_ratios]
    assert all((scale * ratio).denominator == 1 for ratio in all_ratios)
    fast_periods = [int(scale * ratio) for ratio in fast_ratios]
    seed = horizon // 40 if early else 381 * horizon // 1000
    columns, starts, carries, fast_cells = carry_columns(
        horizon, [period - 2 * q for period in fast_periods], seed)
    omitted = {(1, starts[-1]), (2, starts[-1]), (2, starts[-2])}
    deadlines = dict(enumerate(fast_periods))
    deadlines["root"] = int(scale * root_ratio)
    width = horizon - 1
    _, _, streams = lattices([F(199, 200) * beta for beta in slow_ratios])
    inserted = defaultdict(list)
    tail = []
    for i, (rate, phase) in enumerate(streams):
        label = ("slow", i)
        deadlines[label] = int(scale * slow_ratios[i])
        for date in first_dates(rate, phase):
            if date >= 3:
                tail.append(label)
            else:
                row = floor(date)
                rank = 1 + floor((date - row) * width)
                inserted[row, rank].append(label)

    days = ["root"] * (3 if early else 1)
    ordinary_wait = Counter()
    previous = {}
    for row in range(3):
        if row == 1 and not early:
            days.append("root")
        for rank in range(1, width + 1):
            days.extend(inserted.pop((row, rank), ()))
            if rank == seed:
                if row == 0 and not early:
                    days.append("root")
                if row in (1, 2):
                    days.append(fast_cells.pop((row, "first seed"), None))
                if row == 1 and early:
                    days.append(fast_cells.pop((row, "second seed"), None))
            if (row, rank) in omitted:
                continue
            if rank in columns:
                days.append(fast_cells.pop((row, rank), None))
            else:
                label = ("ordinary", rank)
                days.append(label)
                day = len(days)
                ordinary_wait[label] = max(ordinary_wait[label], day - previous.get(label, 0))
                previous[label] = day
        if row == 1 and not early:
            days.append(fast_cells.pop((row, "second seed"), None))
    days.extend(tail)
    assert not inserted and not fast_cells

    # Solve M/P - n_high/(P(P+1)) + sum_exceptional(1/d) = 1.
    weight = sum(1 / ratio for ratio in all_ratios)
    high_count = (len(ordinary_wait) + weight - scale) * (scale + 1)
    assert high_count.denominator == 1 and 0 <= high_count <= len(ordinary_wait)
    for i, label in enumerate(sorted(ordinary_wait, key=ordinary_wait.get, reverse=True)):
        deadlines[label] = scale + (i < high_count)
    assert horizon == len(deadlines) + sum(c - 1 for c in carries) - q
    assert sum(F(n, d) for d, n in Counter(deadlines.values()).items()) == 1
    check_days(days, deadlines)
    return len(deadlines), len(days)


if __name__ == "__main__":
    choices = [F(11, 10), F(4, 3), F(3, 2), F(2), F(5, 2), F(4)]
    profiles = 0
    windows = 0
    for size in range(1, 7):
        for ratios in combinations_with_replacement(choices, size):
            rates = sum(1 / r for r in ratios)
            # Make the trial rate nonintegral while preserving its integer part.
            extra = min(F(1, 100), (floor(rates) + 1 - rates) / (2 * rates))
            periods = [r / (1 + extra) for r in ratios]
            windows += check_windows(periods)
            profiles += 1
    cases = [
        (15255, 15252, [F(4, 3), F(8, 5), F(2), F(8, 3)]),
        (15255, 15250, [F(8, 5)] * 8),
        (15255, 15251, [F(4, 3)] * 5),
        (19215, 19205, [F(16, 15)] * 3 + [F(8, 7)] * 3
         + [F(4, 3)] * 2 + [F(8, 5)] * 2 + [F(2)] * 2 + [F(8, 3)]),
    ]
    for scale, horizon, ratios in cases:
        for early in (False, True):
            replay(scale, horizon - int(early), early, ratios)
    print(f"Verified {profiles} profiles at {windows} phase samples and "
          f"{2 * len(cases)} physical and compacted unit-density calendars.")
