"""Three-visit words for balanced counts near h and 2h, using signed rank changes."""

from collections import defaultdict
from random import Random

from verify_theorems import verify_schedule


def take(pool, count):
    if count > len(pool):
        raise ValueError("insufficient labels for the packet construction")
    return [pool.pop() for _ in range(count)]


def reserve_long_labels(x, y, offsets, count):
    """Put count nonnegative donors in y, swapping in positive x labels as needed."""
    missing = max(0, count - sum(offsets[t] >= 0 for t in y))
    if not missing:
        return
    donors = [j for j, t in enumerate(x) if offsets[t] > 0]
    receivers = [j for j, t in enumerate(y) if offsets[t] < 0]
    for i, j in zip(take(donors, missing), take(receivers, missing)):
        x[i], y[j] = y[j], x[i]


def real_payment(label, first, second):
    return (first + second + [label], first + [label] + second, [label] + first + second)


def packet_rows(real_offsets: dict[int, int], virtual_offsets: dict[int, int]
                ) -> tuple[list[int], list[int], list[int]]:
    """Permute all labels three times, with no endpoint guards.

    Every real step is at most that label's offset. Each virtual label's total
    displacement from row one to row three is at most its offset. With maximum
    absolute offset W >= 1, 2*sum(real) + sum(virtual) >= 100*(W+1)**4 suffices.
    Smaller inputs are attempted too, and can exhaust a donor pool (ValueError).
    """
    if real_offsets.keys() & virtual_offsets.keys():
        raise ValueError("real and virtual labels must be disjoint")
    positive, negative = defaultdict(list), defaultdict(list)
    neutral = []
    rows = [[], [], []]
    width = 1

    def emit(first, second, third):
        for row, block in zip(rows, (first, second, third)):
            row.extend(block)

    for real, offsets in ((True, real_offsets), (False, virtual_offsets)):
        for t, shift in offsets.items():
            width = max(width, abs(shift))
            cap = (2 if real else 1) * shift
            if cap > 0:
                positive[real, cap].append(t)
            elif cap < 0:
                negative[real, -cap].append(t)
            else:
                neutral.append(t)

    # Real-real chains need one leading block per pair of shift sizes.
    leading = {}
    buffer = width * (width + 1) // 2
    for (real, p), pool in positive.items():
        if real:
            leading[p] = take(pool, min(buffer, len(pool)))

    for (real_need, q), needs in sorted(negative.items()):
        for (real_donor, p), donors in sorted(positive.items()):
            batches = min(len(donors) // q, len(needs) // p)
            if not batches:
                continue
            if real_need and real_donor:
                # Each full capacity batch contains two ordinary real-real tiles.
                previous = take(leading[p], q // 2)
                rows[0].extend(previous)
                rows[1].extend(previous)
                for _ in range(2 * batches):
                    d, n = take(donors, q // 2), take(needs, p // 2)
                    emit(d + n, n + d, n + previous)
                    previous = d
                rows[2].extend(previous)
            else:
                for _ in range(batches):
                    d, n = take(donors, q), take(needs, p)
                    if real_donor:
                        mid = n[:p // 2] + d + n[p // 2:]
                    elif real_need:
                        mid = d[:q // 2] + n + d[q // 2:]
                    else:
                        mid = d + n
                    emit(d + n, mid, n + d)

    donors = [t for pool in positive.values() for t in pool]
    for (real, q), needs in negative.items():
        for label in needs:
            if real:
                emit(*real_payment(label, take(donors, q // 2), take(donors, q // 2)))
            else:
                d = take(donors, q)
                emit(d + [label], d + [label], [label] + d)

    tail = donors + [t for pool in leading.values() for t in pool] + neutral
    emit(tail, tail, tail)
    return rows[0], rows[1], rows[2]


def make_rows(offsets, m, x, width, stable):
    """Frame the core with the guards needed for actual calendar dates."""
    if stable:
        safe = [t for t in range(m) if offsets[t] >= 0]
        prefix, suffix = take(safe, width), take(safe, width)
        heads = (prefix, prefix, prefix)
        reserved = set(prefix + suffix)
    else:
        prefix = list(range(width))
        donors = [t for t in x if offsets[t] > 0]
        suffix = take(donors, width)
        heads = ([], [], [])
        reserved = set(prefix + suffix)
        for label in prefix:
            q = max(0, -offsets[label])
            first, second = take(donors, q), take(donors, q)
            reserved.update(first + second)
            for row, block in zip(heads, real_payment(label, first, second)):
                row.extend(block)

    real = {t: offsets[t] for t in range(m) if t not in reserved}
    virtual = {t: offsets[t] for t in x if t not in reserved}
    return tuple(head + row + suffix for head, row in zip(heads, packet_rows(real, virtual)))


def construct(short_deadlines, long_deadlines, *, require_bound=True):
    """Return a visit sequence; label i indexes short_deadlines + long_deadlines."""
    m = len(short_deadlines)
    r, odd = divmod(len(long_deadlines), 2)
    h = m + r
    if odd or any(d < 1 for d in (*short_deadlines, *long_deadlines)):
        raise ValueError("expected positive deadlines and an even number of long labels")
    offsets = [d - h for d in short_deadlines] + [d - 2 * h for d in long_deadlines]
    width = max(1, max(map(abs, offsets), default=0))
    if m < 2 * width:
        raise ValueError("the number of shorts must be at least twice the width")
    ordered = sorted(range(m, m + 2 * r), key=offsets.__getitem__)
    y, x = ordered[:r], ordered[r:]
    net = 2 * sum(offsets[:m]) + sum(offsets[t] for t in x)
    if require_bound and net < 100 * (width + 1) ** 4:
        raise ValueError("net capacity below the theorem bound")

    stable = sum(s >= 0 for s in offsets[:m]) >= 2 * width
    if not stable:
        reserve_long_labels(x, y, offsets, 2 * width**2 + 2 * width)
    first, middle, third = make_rows(offsets, m, x, width, stable)
    # At virtual column pos, the j-th middle-row long needs these two bounds.
    holes = [pos for pos, t in enumerate(middle, 1) if t >= m]
    dangerous = set()
    for j, pos in enumerate(holes, 1):
        if max(h + pos, 2 * h + j - pos) > 2 * h - width:
            dangerous.add(pos)
    safe = [t for t in y if offsets[t] >= 0]
    large = iter(take(safe, len(dangerous)))
    remaining = iter([t for t in y if offsets[t] < 0] + safe)
    middle_longs = [next(large) if pos in dangerous else next(remaining) for pos in holes]
    labels = iter(middle_longs)
    second = [t if t < m else next(labels) for t in middle]
    last_longs = [t for t in third if t >= m]
    return first + second + third + middle_longs + last_longs + middle_longs


def check():
    rng = Random(170821)
    small = 0
    large = 0

    def verify(short, long, bound):
        h = len(short) + len(long) // 2
        a = [h + s for s in short]
        b = [2 * h + s for s in long]
        verify_schedule(3, a + b, construct(a, b, require_bound=bound))

    for width in range(1, 8):
        for stable in (False, True):
            for _ in range(30):
                shorts = [rng.randint(-width, width) for _ in range(12 * width)]
                if stable:
                    shorts += [0] * (2 * width)
                else:
                    shorts = [rng.randint(-width, -1) for _ in shorts]
                # Include unequal widths, mixed capacities, and scarce donor types.
                top = [rng.randint(-width, width) for _ in range(30 * width)]
                top += [width] * (60 * width**2)
                longs = [-width] * len(top) + top
                rng.shuffle(shorts)
                rng.shuffle(longs)
                verify(shorts, longs, False)
                small += 1

    for width in (1, 2, 3, 4):
        for stable in (False, True):
            # Fixed endpoints exercise both branches; x includes each deficit size.
            shorts = [-q for q in range(1, width + 1) for _ in range(24)]
            if stable:
                shorts += [s for s in range(width + 1) for _ in range(28)]
            top = [s for s in range(-width, width + 1) for _ in range(24)]
            net = 2 * sum(shorts) + sum(top)
            deficit = 100 * (width + 1) ** 4 - net
            n, rem = divmod(max(0, deficit), width)
            top.extend([width] * n)
            if rem:
                top.append(rem)
            longs = [-width] * len(top) + top
            rng.shuffle(shorts)
            rng.shuffle(longs)
            verify(shorts, longs, True)
            large += 1

    # Force each of the four donor/recipient combinations to be the only one.
    for width in range(1, 7):
        for real_donor in (False, True):
            for real_recipient in (False, True):
                for q in range(1, width + 1):
                    for s in range(1, width + 1):
                        shorts, top = [0] * (2 * width), []
                        needs = shorts if real_recipient else top
                        donors = shorts if real_donor else top
                        needs.extend([-q] * (2 * s * width + 1))
                        donors.extend([s] * (12 * width**2 + 10))
                        verify(shorts, [-width] * len(top) + top, False)
                        small += 1

    # No virtual columns: only real-real trains and the end guards remain.
    width = 2
    shorts = [-2] * 60 + [1] * (50 * (width + 1) ** 4 + 120)
    verify(shorts, [], True)
    print(f"Verified {large + 1} theorem-scale and {small} smaller packet schedules.")

    def verify_core(real, virtual):
        rows = packet_rows(real, virtual)
        labels = real.keys() | virtual.keys()
        for row in rows:
            assert len(row) == len(labels) and set(row) == labels
        a, b, c = ({t: i for i, t in enumerate(row)} for row in rows)
        assert all(max(b[t] - a[t], c[t] - b[t]) <= step for t, step in real.items())
        assert all(c[t] - a[t] <= step for t, step in virtual.items())

    verify_core({}, {})
    verify_core({8: 0}, {-7: 0})
    core_count = 2
    for width in (1, 2, 3, 4):
        for real_bank in (False, True):
            short = [s for s in range(-width, width + 1) for _ in range(rng.randrange(2, 30))]
            top = [s for s in range(-width, width + 1) for _ in range(rng.randrange(2, 30))]
            deficit = 100 * (width + 1) ** 4 - 2 * sum(short) - sum(top)
            bank = short if real_bank else top
            capacity = (2 if real_bank else 1) * width
            bank.extend([width] * ((deficit + capacity - 1) // capacity))
            rng.shuffle(short)
            rng.shuffle(top)
            # Interlace negative and positive sparse IDs so label order carries no type.
            real = {6 * i - len(short) * 6: s for i, s in enumerate(short)}
            virtual = {6 * i - len(top) * 3 + 1: s for i, s in enumerate(top)}
            verify_core(real, virtual)
            core_count += 1
    print(f"Verified {core_count} standalone permutation cores.")


if __name__ == "__main__":
    check()
