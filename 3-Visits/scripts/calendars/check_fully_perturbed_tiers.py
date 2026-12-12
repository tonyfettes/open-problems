"""Construct 3-Visits schedules near the three periods 2g, 3g, 6g."""
from math import lcm
from random import Random

from verify_theorems import verify_schedule


def terminal_count(horizon, long_deadlines):
    """Number of short or middle visits to put at the end of the first round."""
    c = len(long_deadlines)
    return max([0] + [horizon - c + j - d
                      for j, d in enumerate(sorted(long_deadlines), 1)])


def construct(g, width, short, middle, long):
    """Number tasks in input order, concatenating the three groups."""
    a, b, c = len(short), len(middle), len(long)
    if not 1 <= width < g or min(a, c) < 200 * width:
        raise ValueError("the scale and group sizes must satisfy the theorem")
    for ds, center in ((short, 2 * g), (middle, 3 * g), (long, 6 * g)):
        if any(d < 1 or abs(d - center) > width for d in ds):
            raise ValueError("deadline outside its band")
    deadlines = list(short) + list(middle) + list(long)
    scale = lcm(*set(deadlines))
    if sum(scale // d for d in deadlines) > scale:
        raise ValueError("density exceeds one")
    horizon = 3 * a + 2 * b + c
    count = terminal_count(horizon, long)

    # A reserves its third visit at the horizon, B its second visit.
    eligible = [i for i in range(a) if 3 * deadlines[i] >= horizon]
    eligible.extend(i for i in range(a, a + b) if 2 * deadlines[i] >= horizon)
    assert len(eligible) >= count
    selected = set(eligible[:count])
    reserved = {}
    for last, i in enumerate(eligible[:count], horizon - count + 1):
        visits = 3 if i < a else 2
        gap = (horizon + visits - 1) // visits
        first = last - (visits - 1) * gap
        for date in (first, first + gap, first + 2 * gap):
            assert date > 0 and date not in reserved
            reserved[date] = i

    # Run the remaining tasks on the calendar obtained by skipping reserved days.
    a_tasks = [i for i in range(a) if i not in selected]
    b_tasks = [i for i in range(a, a + b) if i not in selected]
    lane_count = min(horizon, 6 * g - 60 * width) // 6
    a_lanes = (len(a_tasks) + 1) // 2
    b_lanes = (len(b_tasks) + 2) // 3
    ordinary_horizon = 3 * len(a_tasks) + 2 * len(b_tasks) + c
    assert 0 <= ordinary_horizon - 6 * lane_count <= a_lanes
    assert a_lanes + b_lanes <= lane_count
    calendar = {}
    for group, tasks, lanes, offset in ((2, a_tasks, a_lanes, 0),
                                        (3, b_tasks, b_lanes, a_lanes)):
        for j, i in enumerate(tasks):
            first = 1 + offset + j % lanes + (j // lanes) * lane_count
            for k in range(3):
                date = first + k * group * lane_count
                assert date not in calendar
                calendar[date] = i

    order = sorted(range(a + b, len(deadlines)), key=deadlines.__getitem__)
    word = []
    day = ordinary_day = long_visits = 0
    while len(word) < 3 * len(deadlines):
        day += 1
        if day in reserved:
            word.append(reserved[day])
            continue
        ordinary_day += 1
        if ordinary_day in calendar:
            word.append(calendar[ordinary_day])
        elif long_visits < 3 * c:
            word.append(order[long_visits % c])
            long_visits += 1
    return word


def check_examples():
    rng = Random(316)
    profiles = shifted = only_middle = 0
    for w in range(1, 5):
        g = 240 * w
        a, b, c = 200 * w, 320 * w, 200 * w
        exact = ([2 * g] * a, [3 * g] * b, [6 * g] * c)
        verify_schedule(3, sum(exact, []), construct(g, w, *exact))
        profiles += 1
        if w >= 2:
            # Exactly one short task qualifies, so both tiers must be reserved.
            groups = ([2 * g + w] + [2 * g] * (a - 1), [3 * g + w] * b,
                      [6 * g - w] * (c + 1))
            assert terminal_count(6 * g + 1, groups[-1]) == w + 1
            verify_schedule(3, sum(groups, []), construct(g, w, *groups))
            profiles += 1
            shifted += 1
            middle_only = ([2 * g] * a, groups[1], groups[2])
            verify_schedule(3, sum(middle_only, []), construct(g, w, *middle_only))
            profiles += 1
            shifted += 1
            only_middle += 1
        for rep in range(55):
            a = rng.randint(200 * w, max(200 * w, 7 * g // 5))
            bmax = (6 * g - 3 * a - 200 * w - 5 * w) // 2
            if bmax < 0:
                continue
            b = rng.randint(0, bmax) if rep % 11 else 0
            def band(center, size):
                return [center + rng.randint(-w, w) for _ in range(size)]
            if rep % 4 == 0:
                short, middle = band(2 * g, a), band(3 * g, b)
                target = 6 * g - rng.randint(62 * w, 75 * w)
            else:
                target = 6 * g + rng.randint(-w, 2 * w)
                short = [2 * g + (0 if rep % 4 == 1 else w)] * a
                middle = [3 * g + w] * b
            c = target - 3 * a - 2 * b
            if c < 200 * w:
                continue
            long = [6 * g - w] * c if rep % 3 else band(6 * g, c)
            scale = lcm(*set(short + middle + long))
            if sum(scale // d for d in short + middle + long) > scale:
                continue
            verify_schedule(3, short + middle + long,
                            construct(g, w, short, middle, long))
            count = terminal_count(target, long)
            shifted += count > 0
            only_middle += count > 0 and 3 * max(short) < target
            profiles += 1
    assert shifted and only_middle
    print(f"Verified {profiles} three-band schedules, {shifted} with reserved "
          f"terminal dates, {only_middle} with only middle tasks eligible.")


if __name__ == "__main__":
    check_examples()
