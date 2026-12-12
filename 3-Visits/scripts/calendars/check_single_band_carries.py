"""Replay modular return chains, retaining every prescribed or idle cell."""

from collections import Counter
from fractions import Fraction
from math import lcm

from check_sparse_slow_pair import check_days


def carry_columns(horizon, periods, seed):
    """A shifted visit uses the same placeholder one row later."""
    seed1, seed2 = "first seed", "second seed"
    predecessor = [(0, seed1), (0, seed2)]
    previous = seed
    columns = set()
    starts, carries = [], []
    exceptional = {}
    for label, period in enumerate(periods):
        # Eight spare days cover integer row boundaries and the seed dates.
        carry, start = divmod(horizon + previous, period - 8)
        assert carry >= 1 and start > 0
        own = [start + j * (period - 8) for j in range(carry)]
        assert all(0 < p < horizon and p not in columns for p in own)
        columns.update(own)
        dates = [(0, p) for p in own[:3]]
        dates.extend((row + 1, p) for row, p in predecessor[:3 - len(dates)])
        assert len(dates) == 3
        for position in dates:
            assert position not in exceptional
            exceptional[position] = label
        starts.append(start)
        carries.append(carry)
        previous, predecessor = start, dates
    assert seed not in columns
    return columns, starts, carries, exceptional


def check_calendar(horizon, root, ratios, seed, ordinary_offset, *, exact=False,
                   slow=None):
    width = horizon - 1
    early_root = root <= Fraction(1, 2)
    periods = [int(horizon * ratio) for ratio in ratios]
    deadlines = dict(enumerate(periods))
    deadlines["root"] = int(horizon * root)
    columns, starts, carries, exceptional = carry_columns(horizon, periods, seed)
    late_cut = None
    if slow is not None:
        assert slow > 1
        slow_period = int(slow * horizon)
        if slow_period - 8 < horizon + starts[-1]:
            # The slow link takes one first-row column, then translated dates.
            columns, starts, carries, exceptional = carry_columns(
                horizon, periods + [slow_period], seed)
            assert carries[-1] == 1
            deadlines[len(periods)] = slow_period
        else:
            # Zero columns. Insert at the same interior rank of the second
            # and third rows, then after the third row. Keep strict slack
            # on the real first date even at the one-column threshold.
            late_cut = min(width - 12, slow_period - horizon - 12)
            assert starts[-1] < late_cut < width
            deadlines["slow"] = slow_period
    omit = {(1, starts[-1]), (2, starts[-1]), (2, starts[-2])}
    assert not omit.intersection(exceptional)

    ranks = [list(range(width + 1)) for _ in range(3)]
    ordinary = [p for p in range(1, width + 1) if p not in columns]
    if exact:
        # All ordinary deadlines are H or H+1. The middle prefix, any
        # charged suffix, and the last first-row position receive H+1.
        # Divisibility in exact_family() makes the required count integral.
        assert not early_root
        gain = sum(Fraction(horizon, period) for period in deadlines.values())
        gain -= sum(carries) + 1
        high_count = gain * (horizon + 1)
        assert high_count.denominator == 1 and 0 < high_count < len(ordinary)
        def needs_extra_day(p):
            return p < starts[-1] or p == width or (late_cut is not None and p >= late_cut)

        priority = sorted(ordinary, key=needs_extra_day, reverse=True)
        for i, p in enumerate(priority):
            deadlines["ordinary", p] = horizon + (i < high_count)
    else:
        # Move one deficient label four ranks earlier on both returns.
        # Its donors each move right one day in a region beyond the cuts.
        cut = max(seed, starts[-1], starts[-2])
        limit = width - 2 if late_cut is None else late_cut
        end = next(r for r in range(cut + 11, limit)
                   if all(p not in columns for p in range(r - 10, r + 1)))
        for row in (1, 2):
            ranks[row].insert(end - 4 * row, ranks[row].pop(end))
        for p in ordinary:
            deadlines["ordinary", p] = horizon + ordinary_offset
        deadlines["ordinary", end] = horizon - 2

    def take(row, position):
        return exceptional.pop((row, position), None)

    word = ["root"] * (3 if early_root else 1)
    for row in range(3):
        if row == 1 and not early_root:
            word.append("root")
        for p in range(1, width + 1):
            if p == late_cut and row in (1, 2):
                word.append("slow")
            if p == seed:
                if row == 0 and not early_root:
                    word.append("root")
                if row in (1, 2):
                    word.append(take(row, "first seed"))
                if row == 1 and early_root:
                    word.append(take(row, "second seed"))
            if (row, p) in omit:
                continue
            if p in columns:
                word.append(take(row, p))
            else:
                word.append(("ordinary", ranks[row][p]))
        if row == 1 and not early_root:
            word.append(take(row, "second seed"))

    if late_cut is not None:
        word.append("slow")
    assert not exceptional
    task_count = len(deadlines)
    assert horizon == task_count + sum(c - 1 for c in carries) - int(late_cut is not None)
    extra_periods = [deadlines["root"], *periods]
    assert max(extra_periods) < task_count
    assert sum(task_count - period for period in extra_periods) > task_count
    density = sum(Fraction(n, d) for d, n in Counter(deadlines.values()).items())
    assert density <= 1
    if exact:
        assert density == 1
    check_days(word, deadlines)
    return set(carries)


def exact_family(t, slow=None):
    # Five deadlines of ratio 2/3 followed by a growing summable tail.
    # Two nonroot labels reserve an extra first-row column. The
    # ordinary fraction requiring H+1 is set by the exact reciprocal gain.
    scale = lcm(3, *(2**j + 1 for j in range(2, t + 1)))
    modulus = 2**t
    if slow is not None:
        scale = lcm(scale, slow.denominator)
        modulus = lcm(modulus, slow.numerator)
    horizon = next(h for h in range(scale, 300_000, scale)
                   if h > 3000 and (h + 1) % modulus == 0)
    head = [Fraction(2, 3)] * 4
    tail = [Fraction(2**j, 2**j + 1) for j in range(2, t + 1)]
    check_calendar(horizon, Fraction(2, 3), head + tail, 381 * horizon // 1000,
                   1, exact=True, slow=slow)


def main():
    families = [
        (747, [756, 781, 809, 867, 911], 261, 1),
        (482, [519, 557, 583, 707, 783, 859], 41, 2),
        (353, [411, 457, 583, 671, 809, 887], 29, 4),
        (293, [308, 393, 445, 657, 739, 819, 919], 29, 5),
        (223, [231, 279, 331, 459, 517, 679, 887], 67, 9),
    ]
    sizes = set()
    tested = Counter()
    for horizon in (4001, 4081, 6007, 7993):
        for root, head, seed, offset in families:
            for tail_count in (2, 4, 6):
                tail = [928, 950, 968, 980, 988, 993][:tail_count]
                ratios = [Fraction(value, 1000) for value in head + tail]
                sizes.update(check_calendar(horizon, Fraction(root, 1000), ratios,
                                            seed * horizon // 1000, offset))
                tested["early root" if root <= 500 else "split root"] += 1
    assert sizes == {1, 2, 3, 4}
    boundary = [Fraction(4, 7), Fraction(3, 5), Fraction(2, 3),
                Fraction(4, 5), Fraction(9, 10), Fraction(19, 20)]
    for horizon in (4000, 4080):
        check_calendar(horizon, Fraction(1, 2), boundary, horizon // 40, 3)
        tested["half-period root"] += 1
    for t in range(1, 6):
        exact_family(t)
        tested["exact density one"] += 1
    for t in range(1, 6):
        exact_family(t, Fraction(4, 3))
        tested["one slow column at density one"] += 1
    exact_family(1, Fraction(8, 3))
    tested["zero slow columns at density one"] += 1

    for horizon in (4001, 6007):
        for root, head, seed_ratio, offset in (families[0], families[1], families[3]):
            seed = seed_ratio * horizon // 1000
            ratios = [Fraction(v, 1000) for v in head + [929, 932, 938, 943, 946, 956, 962, 967, 972, 980]]
            periods = [int(ratio * horizon) for ratio in ratios]
            _, starts, _, _ = carry_columns(horizon, periods, seed)
            transition = horizon + starts[-1]
            for slow_period in (transition - 48, transition + 48, 2 * horizon, 3 * horizon):
                slow = Fraction(slow_period, horizon)
                check_calendar(horizon, Fraction(root, 1000), ratios, seed,
                               offset + 1, slow=slow)
                shape = "early" if root <= 500 else "split"
                branch = "one column" if slow_period < transition else "zero columns"
                tested[f"{shape} root, slow task with {branch}"] += 1

    print(f"Verified {sum(tested.values())} physical and compacted calendars "
          f"with faster-task relative deficits summing above one: {dict(tested)}")


if __name__ == "__main__":
    main()
