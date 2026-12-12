"""Construct 3-Visits schedules with deadlines 2g, 3g and a band around 6g."""

from math import lcm
from random import Random

from check_harmonic_off_count import construct as binary_word
from check_ternary_harmonic import construct as ternary_word
from check_upper_deadline import two_period_word


def mixed_lane(g, a, b):
    """Everything except one (2,3,6) lane consists of full single-tier lanes."""
    assert a % 2 == b % 3 == 1 and a // 2 + b // 3 == g - 1
    local_words = []
    for task in range(0, a - 1, 2):
        local_words.append([task, task + 1] * 3)
    for task in range(a, a + b - 1, 3):
        local_words.append([task, task + 1, task + 2] * 3)
    x, y, z = a - 1, a + b - 1, a + b
    local_words.append([x, x, y, x, z, y, y, z, z])
    events = [(g * row + lane, task) for lane, word in enumerate(local_words)
              for row, task in enumerate(word)]
    return [task for _, task in sorted(events)]


def periodic_calendar(g, a, b, prefix=1, suffix=0):
    calendar = [None] * (6 * g)
    split = g - (b + 2) // 3
    assert prefix <= split
    for start, stop, period, lanes in ((0, a, 2, range(split)), (a, a + b, 3, range(split, g))):
        protected = []
        spare = []
        for lane in lanes:
            for phase in range(period):
                protects_start = lane < prefix and phase == 0
                protects_end = lane >= g - suffix and phase == 5 % period
                (protected if protects_start or protects_end else spare).append((lane, phase))
        assert len(protected) <= stop - start <= len(protected) + len(spare)
        for task, (lane, phase) in zip(range(start, stop), protected + spare):
            for t in range(phase, 6, period):
                calendar[lane + t * g] = task
    assert calendar[0] == 0
    return calendar


def spare_slots(calendar, a, b, c):
    visits = [0] * (a + b + c)
    free_count = 0
    result = []
    for _ in range(3):
        for task in calendar:
            if task is None:
                task = a + b + free_count % c
                free_count += 1
            if visits[task] < 3:
                result.append(task)
                visits[task] += 1
    assert all(k == 3 for k in visits)
    return result


def retire_shortest(calendar, ds, a, b):
    first_long = a + b
    order = sorted(range(first_long, len(ds)), key=ds.__getitem__)
    # Each B has occurred twice. Reserve only its first phase in the next cycle.
    reserved = {}
    seen = set()
    for phase, task in enumerate(calendar):
        if task is not None and task >= a and task not in seen:
            reserved[phase] = task
            seen.add(task)
    assert len(reserved) == b and 0 not in reserved
    served = 0
    word = []
    for task in calendar:
        if task is not None:
            word.append(task)
        elif served < len(order):
            word.append(order[served])
            served += 1
    todo = order[served:] + order * 2
    j = 0
    for phase in range(max(max(reserved, default=-1) + 1, len(todo) + b)):
        if phase in reserved:
            word.append(reserved[phase])
        elif j < len(todo):
            word.append(todo[j])
            j += 1
    assert j == len(todo)
    return word


def construct(g, a, b, long_deadlines, width=1):
    """Task IDs index the a short tasks, then the b middle tasks, then the supplied list."""
    long_deadlines = list(long_deadlines)
    if g < 1 or min(a, b) < 0 or width < 1 or any(abs(d - 6 * g) > width for d in long_deadlines):
        raise ValueError("invalid tier or multiplicity")
    if width > 1 and not (width < g and a >= 2 * width):
        raise ValueError("the wider-band theorem requires width < g and a >= 2 * width")
    c = len(long_deadlines)
    ds = [2 * g] * a + [3 * g] * b + long_deadlines
    scale = lcm(*set(ds))
    if sum(scale // d for d in ds) > scale:
        raise ValueError("density exceeds one")
    if not ds or min(ds) >= len(ds):
        return list(range(len(ds))) * 3
    if c == 0:
        return two_period_word(ds)
    if a == 0:
        return binary_word(3 * g, [3 * g] * b, long_deadlines)
    if b == 0 and width == 1:
        return ternary_word(2 * g, [2 * g] * a, long_deadlines)

    if (a + 1) // 2 + (b + 2) // 3 > g:
        assert c == 1 and long_deadlines[0] >= 6 * g
        return mixed_lane(g, a, b)

    available = 6 * g - 3 * a - 2 * b
    if width > 1:
        deferred = max(0, c - available)
        calendar = periodic_calendar(g, a, b, width + deferred, width - deferred)
        return retire_shortest(calendar, ds, a, b)
    calendar = periodic_calendar(g, a, b)
    assert available == calendar.count(None)
    if available > c:
        return spare_slots(calendar, a, b, c)
    assert available == c and max(long_deadlines) >= 6 * g
    return retire_shortest(calendar, ds, a, b)


def verify(g, a, b, long_deadlines, width=1):
    ds = [2 * g] * a + [3 * g] * b + long_deadlines
    dates = [[] for _ in ds]
    word = construct(g, a, b, long_deadlines, width)
    assert len(word) == 3 * len(ds)
    for day, task in enumerate(word, 1):
        assert 0 <= task < len(ds)
        dates[task].append(day)
    for d, t in zip(ds, dates):
        assert len(t) == 3
        assert t[0] <= d and t[1] - t[0] <= d and t[2] - t[1] <= d, (d, t)


def check_examples():
    checked = 0
    cases = [0, 0, 0]
    for g in range(1, 7):
        h = 6 * g
        scale = lcm(2 * g, 3 * g, h - 1, h, h + 1)
        weights = [scale // d for d in (2 * g, 3 * g, h - 1, h, h + 1)]
        for a in range(2 * g + 1):
            for b in range(3 * g + 1):
                budget = scale - a * weights[0] - b * weights[1]
                if budget < 0:
                    continue
                for low in range(budget // weights[2] + 1):
                    middle_budget = budget - low * weights[2]
                    for mid in range(middle_budget // weights[3] + 1):
                        high_budget = middle_budget - mid * weights[3]
                        for high in range(high_budget // weights[4] + 1):
                            long_ds = [h - 1] * low + [h] * mid + [h + 1] * high
                            verify(g, a, b, long_ds)
                            checked += 1
                            if min(a, b, len(long_ds)) > 0:
                                mixed = (a + 1) // 2 + (b + 2) // 3 > g
                                tight = 3 * a + 2 * b + len(long_ds) == h
                                cases[0 if mixed else 1 if tight else 2] += 1
    print("Exhaustive profiles for g=1..6:", checked)
    print("Three nonempty tiers, mixed / tight / spare:", *cases)

    rng = Random(2371)
    shuffled = 0
    for g in (1, 2, 3, 7, 13, 41, 105):
        h = 6 * g
        for _ in range(120):
            a = rng.randint(1, max(1, 2 * g - 1))
            b = rng.randint(1, max(1, (h - 3 * a - 1) // 2))
            c = h - 3 * a - 2 * b
            if c < 1:
                continue
            low = rng.randrange((c + 1) // 2)
            long_ds = [h - 1] * low + [h + 1] * (c - low)
            rng.shuffle(long_ds)
            verify(g, a, b, long_ds)
            shuffled += 1
    print("Shuffled tight profiles:", shuffled)


def check_wider():
    rng = Random(23661)
    checked = deferred = mixed = overlapping = below_three = 0
    for width in range(2, 8):
        for g in (width + 1, (3 * width + 3) // 2, 2 * width, 3 * width,
                  4 * width, 6 * width, 12 * width, 24 * width):
            h = 6 * g
            for _ in range(150):
                a = rng.randint(2 * width, 2 * g - 1)
                b = rng.randint(0, (h - 3 * a - 1) // 2)
                available = h - 3 * a - 2 * b
                extra = rng.randrange(available * width // h + 1)
                c = max(1, available + extra - rng.randrange(3))
                # Lower individual deadlines until the exact density budget is attained.
                ds = [h + width] * c
                scale = lcm(*range(h - width, h + width + 1), 2 * g, 3 * g)
                budget = scale - a * (scale // (2 * g)) - b * (scale // (3 * g))
                remaining = budget - c * (scale // (h + width))
                assert remaining >= 0
                for i in range(c):
                    d = rng.randint(h - width, h + width)
                    cost = scale // d - scale // (h + width)
                    if cost <= remaining:
                        ds[i] = d
                        remaining -= cost
                rng.shuffle(ds)
                verify(g, a, b, ds, width)
                checked += 1
                deferred += c > available
                mixed += (a + 1) // 2 + (b + 2) // 3 > g
                overlapping += 2 * width > g
                below_three += a < 3 * width
    assert deferred and mixed and overlapping and below_three
    print("Wider profiles / deferred / mixed / overlapping guards / a<3w:",
          checked, deferred, mixed, overlapping, below_three)


if __name__ == "__main__":
    check_examples()
    check_wider()
