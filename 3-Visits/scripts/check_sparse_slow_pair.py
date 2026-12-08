"""Replay the packet calendars for sparse deadlines near 3h/2 and 3h."""

from collections import Counter
from fractions import Fraction
from math import ceil, isqrt

from check_sparse_exact_two_three import SEEDS
from verify_theorems import verify_schedule


def check_days(days, deadlines):
    """Check physical days first, retaining idle slots, then check the compact word."""
    visits = {label: [] for label in deadlines}
    for day, label in enumerate(days, 1):
        if label is not None:
            visits[label].append(day)
    for label, dates in visits.items():
        assert len(dates) == 3, (label, dates)
        first, second, third = dates
        assert max(first, second - first, third - second) <= deadlines[label], (
            label, dates, deadlines[label]
        )
    ids = {label: i for i, label in enumerate(deadlines)}
    verify_schedule(3, list(deadlines.values()), [ids[x] for x in days if x is not None])


def residue_packets(a, b):
    pairs = min(a, b)
    packets = ["ML"] * pairs + ["M"] * (a - pairs)
    if b > pairs:
        packets.append("L" * (b - pairs))
    return packets


def check_packets(h, k, s, late_triples, residues, branch, terminal):
    """Build genuine visits and replace placeholder dates according to each packet."""
    high = branch.startswith("high")
    small = branch == "small"
    count_terminal = 3*k if high else (1 if small else 2)
    assert len(terminal) == count_terminal and (high or k == 1)
    extra = ["LLL"] * late_triples + residue_packets(*residues)
    mid_count = 3*s + sum(p.count("M") for p in terminal + extra)
    late_count = sum(p.count("L") for p in terminal + extra)
    m = h - (2*mid_count + late_count + 2)//3
    active = h - 3*s - k
    start = 3*(s + k)
    stride = h - k
    width = 20*k + 1 if high else 3
    radius = 10*(width + mid_count + late_count + 2)
    if not high:
        assert 32*radius + 3*s + 8*k < h

    deadlines = {}
    tail = []
    reserved = {}
    row = [None] * active

    def make(label, deadline):
        assert label not in deadlines
        deadlines[label] = deadline
        return label

    def put(first_day, symbol):
        pos = first_day - start - 1
        assert 0 <= pos < active and row[pos] is None
        row[pos] = symbol
        return symbol

    def schedule_packet(number, packet, upper, lower=None, is_high=False):
        mid = (3*h + 1)//2 + 20*k if is_high else 3*h//2 - 2
        late = 3*h + (20*k if is_high else -2)
        if packet == "MMM":
            a, b, c = [make(("mid", number, j), mid) for j in range(3)]
            reserved[lower] = (a, c, b)
            reserved[upper] = (b, a, c)
            tail.extend((a, b, c))
        elif packet in ("ML", "M"):
            x = make(("mid", number, 0), mid)
            z = make(("late", number, 0), late) if packet == "ML" else None
            reserved[upper] = (x, x, z)
            tail.append(x)
            if z is not None:
                tail.extend((z, z))
        else:
            assert 1 <= len(packet) <= 3 and set(packet) == {"L"}
            labels = [make(("late", number, i), late) for i in range(len(packet))]
            reserved[upper] = tuple(labels + [None] * (3 - len(labels)))
            for label in labels:
                tail.extend((label, label))

    weak = [make(("weak", i), 3*h//2 - 2) for i in range(3*s)]
    early = [make(("early", i), h) for i in range(s + k)]
    upper_symbols = []
    for j, packet in enumerate(terminal):
        day = h + 2*k - len(terminal) + j + 1
        if packet == "ordinary":
            put(day, make(("high", j), h + 20*k))
            continue
        upper = put(day, ("upper column", j))
        upper_symbols.append(upper)
        lower = None
        if packet == "MMM":
            if high:
                first = h//2 + j + 1
            else:
                first = h//2 + (5*radius if j else -5*radius)
            lower = put(first, ("lower column", j))
        schedule_packet(j, packet, upper, lower, high)

    for j, packet in enumerate(extra, len(terminal)):
        upper = put(3*h//4 + j, ("interior column", j))
        schedule_packet(j, packet, upper)

    for i, entry in enumerate(row):
        if entry is None:
            # Positive ordinary deadlines stay below the high-ordinary threshold.
            deadline = h + int(i % 2 == 0 or (small and i == active - 2))
            row[i] = make(("ordinary", i), deadline)

    if high:
        kinds, nominal_twice = {
            "high ordinary": (("high", "ordinary"), 2*h),
            "high middle": (("mid", "weak"), 3*h),
            "high late": (("late",), 6*h),
        }[branch]
        group = [x for x in deadlines if x[0] in kinds]
        limit = (nominal_twice + 1)//2 + 20*k
        strong = sum(deadlines[x] >= limit for x in group)
        assert len(group) >= 20*k and strong < 20*k
        for x in [x for x in group if deadlines[x] < limit][:20*k - strong]:
            deadlines[x] = limit
        assert sum(2*deadlines[x] >= nominal_twice + 40*k for x in group) == 20*k

    assert sum(label[0] in ("ordinary", "early", "high") for label in deadlines) == m
    rows = [row.copy()]
    for step in (1, 2):
        order = rows[-1].copy()
        if not high:
            def move(symbol, target):
                order.insert(target, order.pop(order.index(symbol)))

            if step == 1 and ("lower column", 1) in reserved:
                move(("lower column", 1), h//2 - 4*radius - start - 1)
            if step <= len(upper_symbols):
                sym = upper_symbols[step - 1]
                move(sym, row.index(sym) - 12*radius)
        ranks = {label: j for j, label in enumerate(rows[-1])}
        for j, label in enumerate(order):
            if label[0] == "ordinary":
                assert 0 <= j - ranks[label] <= int(not high)
        rows.append(order)

    days = [label for label in early for _ in range(3)]
    for j, order in enumerate(rows):
        days.extend(reserved[x][j] if x in reserved else x for x in order)
        assert len(days) == h + 2*k + j*stride
        days.extend(weak)
    assert len(days) == 3*h + 3*s
    days.extend(tail)
    assert sum(Fraction(count, d) for d, count in Counter(deadlines.values()).items()) <= 1
    check_days(days, deadlines)


def insert_cuts(order, cuts):
    result = []
    previous = 0
    for cut, label in cuts:
        assert previous < cut <= len(order)
        result.extend(order[previous:cut])
        result.append(label)
        previous = cut
    return result + order[previous:]


def low_ordinary_case(h, deficits, three_middle):
    """Use private guards for each negative offset when every ordinary deadline is at most h."""
    m = h - (2 if three_middle else 1)
    ordinary = [h - u for u in deficits] + [h] * (m - len(deficits))
    exact = list(range(len(deficits), m))
    early = exact.pop()
    # The deficient tasks stay between the first two tenths for three middles.
    prefix = [exact.pop() for _ in range(h//10)] if three_middle else []
    rows = [prefix.copy() for _ in range(3)]
    for i, u in enumerate(deficits):
        u_guard = [exact.pop() for _ in range(u - 1)]
        v_guard = [exact.pop() for _ in range(u - 1)]
        rows[0].extend(u_guard + v_guard + [i])
        rows[1].extend(u_guard + [i] + v_guard)
        rows[2].extend([i] + u_guard + v_guard)
    first_cut = 2*h//10 if three_middle else h//4
    assert len(rows[0]) < first_cut
    for row in rows:
        row.extend(exact)

    b, c = m, m + 1
    half = (3*h + 1)//2
    if three_middle:
        # One middle deadline above 3h/2 pays for the ordinary deficits.
        lower = half - max(deficits)
        debt = sum(Fraction(1, d) for d in ordinary) + Fraction(2, lower)
        high = max(half, ceil(1/(1 - debt)))
        periods = ordinary + [lower, lower, high]
        upper = m + 2
        days = ([early]*3 + rows[0] +
                insert_cuts(rows[1], [(h//10, b), (2*h//10, c), (3*h//10, upper)]) +
                insert_cuts(rows[2], [(4*h//10, b), (5*h//10, c), (6*h//10, upper)]) +
                [b, c, upper])
    else:
        density = sum(Fraction(1, d) for d in ordinary)
        if h % 2:
            mid = half - max(deficits)
            late = ceil(1/(1 - density - Fraction(1, mid)))
        else:
            late = 3*h - max(deficits)
            mid = ceil(1/(1 - density - Fraction(1, late)))
        periods = ordinary + [mid, late]
        days = ([early, early] + rows[0] + [early] +
                insert_cuts(rows[1], [(h//4, b)]) +
                insert_cuts(rows[2], [(h//2, b), (3*h//4, c)]) + [b, c, c])
    for label in range(m, len(periods)):
        x, y, z = [i for i, task in enumerate(days, 1) if task == label]
        assert max(x, y-x, z-y) < periods[label]
    assert sum(Fraction(n, d) for d, n in Counter(periods).items()) <= 1
    check_days(days, dict(enumerate(periods)))


def secondary_dates(m, repeats, residue):
    """Replay all sparse dates at the actual large scale, counting ordinary columns by rank."""
    t = 3
    a, b, s = 3*t, 9*repeats + 9 + residue, 4*repeats
    total0 = 3*m + 2*a + b
    h = (total0 + 6*repeats + 2)//3
    ordinary, middle, late = h + 4*repeats, 3*h//2 - 2, 3*h - 1
    width0 = ceil(max(abs(ordinary - Fraction(total0, 3)),
                      abs(middle - Fraction(total0, 2)), abs(late - total0)))
    unit = 10*(1 + a + b + s + width0)
    buffer = 10**7 * unit
    extras = [7*h//2, 2*h, 6*h//5, 4*h//5] * repeats
    total = total0
    while True:
        weights = [min(3, (total + buffer)//e) for e in extras]
        updated = total0 + sum(weights)
        if updated == total:
            break
        assert total < updated <= total0 + 3*s
        total = updated
    assert weights == [0, 1, 2, 3]*repeats and h == (total + 2)//3
    assert all(j == 0 or j*e < total for j, e in zip(weights, extras))
    assert (Fraction(m, ordinary) + Fraction(a, middle) + Fraction(b, late) +
            sum(Fraction(1, e) for e in extras)) <= 1

    stride = h-1
    active_length = h-3*t-1
    columns = set()
    dates = {}
    periods = {}
    tail = []
    helpers = 0

    def assign(label, period, days):
        assert label not in dates and len(set(days)) == len(days)
        dates[label] = list(days)
        periods[label] = period
        tail.extend([label]*(3 - len(days)))

    def take_column(first):
        assert 3*(t+1) < first <= h+2 and first not in columns
        columns.add(first)
        return [first, first+stride, first+2*stride]

    starts = {1: h//2-1000*unit, 2: h-1000*unit, 3: h//20}
    for i, (j, e) in enumerate(zip(weights, extras)):
        group = [take_column(starts[j]+z) for z in range({0:0, 1:1, 2:1, 3:3}[j])]
        if j:
            starts[j] += len(group)
        chosen = {0: (), 1: (1,), 2: (0, 1), 3: (0,)}[j]
        assign(("extra", i), e, [col[r] for col in group for r in chosen])
        for col in group:
            for r, day in enumerate(col):
                if r not in chosen:
                    assert day <= 3*h-unit
                    assign(("helper", helpers), late, [day])
                    helpers += 1
    assert helpers == 9*repeats <= 6*s

    # Two terminal triples move over 12U ordinary guards. Other late columns stay at 3h/4.
    left = b - helpers
    for first in (h+1, h+2):
        days = take_column(first)
        if first == h+1:
            days[1] -= 12*unit
        days[2] -= 12*unit
        for day in days:
            left -= 1
            assign(("late", left), late, [day])
    for i in range((left+2)//3):
        for day in take_column(3*h//4+i):
            if left:
                left -= 1
                assign(("late", left), late, [day])
    assert left == 0
    assert max(columns - {h+1, h+2}) < h+1-12*unit
    for i in range(3*t):
        assign(("middle", i), middle, [h+3+i+j*stride for j in range(3)])
    for i in range(t+1):
        assign(("retired", i), ordinary, [3*i+1, 3*i+2, 3*i+3])
    assert active_length - len(columns) == m - t - 1
    # Every unlisted ordinary column has first day at most h and moves right by at most 1.
    assert h <= ordinary and stride + 1 <= ordinary
    for i, label in enumerate(tail, 1):
        dates[label].append(3*h+3*t+i)
    used = [d for visits in dates.values() for d in visits]
    assert len(used) == len(set(used)) and max(used) <= 3*h+6*(a+b+s)
    for label, (x, y, z) in dates.items():
        assert x < y < z and max(x, y-x, z-y) <= periods[label], (label, x, y, z)


def half_row_seeds(h, width, copies, rounding):
    """Replay the four small words side by side, shifting each active half-row earlier."""
    s = 4*copies
    q = 28*copies
    shift = width + 1
    first_column = 100*(q+s+shift)
    coordinates = [first_column]
    for i in range(10*copies - 1):
        coordinates.append(coordinates[-1] + (1 + i%3)*shift)
    buffer = 100*(coordinates[-1]+q+s)
    total = 3*h-rounding
    assert buffer < h//10

    column = 0
    active = {}
    after_six = []
    periods = {}
    for num in range(copies):
        for j, (lanes, word) in enumerate(SEEDS):
            e = (total+buffer)//(j+1)+1 if j < 3 else h//4
            assert min(3, (total+buffer)//e) == j and (j == 0 or j*e < total)
            for k, ch in enumerate(word):
                r, c = divmod(k, lanes)
                label = (num, j, ch)
                periods[label] = e if ch == "X" else (h if ch.islower() else 3*h//2)-width
                if r >= 6:
                    after_six.append(label)
                    if ch != "X":
                        assert not ch.islower() and active[label][-1][0] >= 5
                    continue
                day = (r*h)//2 + coordinates[column+c] - r*shift
                active.setdefault(label, []).append((r+1, day))
            column += lanes
    assert column == len(coordinates)
    dates = {key: [day for _, day in active.get(key, [])] for key in periods}
    for i, label in enumerate(after_six, 1):
        dates[label].append(3*h + 6*(q+s) + i)
    used = [day for visits in dates.values() for day in visits]
    assert len(used) == len(set(used))
    for label, (x, y, z) in dates.items():
        assert x < y < z and max(x, y-x, z-y) <= periods[label], (label, x, y, z)


def grouped_half_row_seeds(h, k, deficit, rounding):
    """Replay the grouped columns in (4) and the guards crossed by each bundle."""
    group_size = max(1, k//4)
    shift = 16*(deficit + k + group_size + 2)
    first = h//100000
    buffer = h//2000
    count = 2*group_size + 1  # Includes a partial final group when group_size > 1.
    stride = h-k
    dates = {}
    periods = {}
    tail = []
    used = set()
    total = 3*h - rounding

    def cell(half_row, group, column, member):
        offset = first + 10*shift*(3*group + column) + member
        return half_row*h//2 + offset - half_row*shift

    for table in range(count):
        group, member = divmod(table, group_size)
        cost = 1 + table % 3
        width, word = SEEDS[cost]
        extra_period = (total+buffer)//(cost+1)+1 if cost < 3 else h//4
        assert width == 3 and min(3, (total+buffer)//extra_period) == cost
        for index, symbol in enumerate(word):
            half_row, column = divmod(index, width)
            label = table, symbol
            helper_period = (h if symbol.islower() else 3*h//2) - deficit
            periods[label] = extra_period if symbol == "X" else helper_period
            visits = dates.setdefault(label, [])
            if half_row < 6:
                day = cell(half_row, group, column, member)
                assert day not in used
                used.add(day)
                visits.append(day)
            else:
                tail.append(label)

    # Each parity gives one real bundle in each active row. Match the free
    # ranks in order, then verify their physical gaps and absence of collisions.
    for start in range(0, count, group_size):
        group = start//group_size
        members = min(group_size, count-start)
        for parity in (0, 1):
            for column in range(3):
                starts = [cell(2*r+parity, group, column, 0)-r*stride for r in range(3)]
                assert starts[0]-starts[1] == starts[1]-starts[2] == 2*shift-k
                guard_limit = stride + group_size
                previous = None
                for row, left in enumerate(starts):
                    ranks = [i for i in range(starts[-1], starts[0]+members)
                             if not left <= i < left+members]
                    days = [i+row*stride for i in ranks]
                    assert used.isdisjoint(days)
                    used.update(days)
                    if previous is None:
                        assert max(days) <= guard_limit
                    else:
                        gaps = [day-old for day, old in zip(days, previous, strict=True)]
                        assert min(gaps) >= stride and max(gaps) == stride+members <= guard_limit
                    previous = days

    # A charge-zero label goes entirely to the tail. Other tasks keep their
    # visit order within the tail even when their seed ends in the seventh row.
    zero = count, "X"
    periods[zero] = total+buffer+1
    dates[zero] = []
    tail.extend([zero]*3)
    for day, label in enumerate(tail, 3*h+3*(count+1)+1):
        assert day not in used
        used.add(day)
        dates[label].append(day)
    for label, (a, b, c) in dates.items():
        assert a < b < c and max(a, b-a, c-b) <= periods[label], (label, a, b, c)


def density_example(t):
    """Both bands vary, the density is one, and the old harmonic test misses by u."""
    u = isqrt(t)
    d = (2*t - 2*u)*(2*t + u)*(2*t - 1)*(2*t + 1)
    m = d - 4*t + u
    regular = [(m - 2, d), (1, 2*t*d//(2*t - 1)), (1, 2*t*d//(2*t + 1))]
    middle = [(3*t, 3*t*d//(2*t + u)), (3*t, 3*t*d//(2*t - 2*u))]
    regular_density = sum(Fraction(c, v) for c, v in regular)
    assert regular_density + sum(Fraction(c, v) for c, v in middle) == 1
    h = m + 4*t
    assert h - m/regular_density == u
    assert 2*middle[0][1] < 3*h < 2*middle[1][1]


def main():
    for a in range(40):
        for b in range(40):
            tail = residue_packets(a % 3, b % 3)
            assert 2*(a//3) + b//3 + len(tail) == (2*a + b + 2)//3
    cases = [
        ("high ordinary", ["ordinary"]),
        ("high middle", ["MMM"]),
        ("high late", ["LLL"]),
        ("fallback middle", ["MMM", "MMM"]),
        ("fallback late", ["LLL", "LLL"]),
        ("fallback mixed", ["MMM", "ML"]),
        ("fallback partial", ["ML", "LL"]),
        ("fallback singles", ["M", "M"]),
        ("small", ["MMM"]),
        ("small", ["ML"]),
    ]
    tested = Counter()
    for h in (12000, 12001):
        for name, packet in cases:
            high = name.startswith("high")
            small = name == "small"
            has_complete_terminal_packets = high or name in (
                "fallback middle", "fallback late", "fallback mixed"
            )
            residues = [(a, b) for a in range(3) for b in range(3)]
            if not has_complete_terminal_packets:
                residues = [(0, 0)]
            for k in ((1, 2) if high else (1,)):
                terminal = packet*(3*k) if high else packet
                for a, b in residues:
                    s = 0 if small else 1 + (h % 2)
                    l = 0 if small else 1
                    if name == "high middle":
                        s += (11*k + 2)//3
                    if name == "high late":
                        l += (11*k + 2)//3
                    check_packets(h, k, s, l, (a, b), name, terminal)
                    tested[name] += 1
    for h in (400, 401, 800, 801):
        for deficits in ([1], [2, 1], [5, 3, 1], [2, 2, 2, 2]):
            for three in (False, True):
                low_ordinary_case(h, deficits, three)
                tested['small all ordinary at most h'] += 1
    for m in (10**13, 10**13+1):
        for repeats in (1, 2):
            for residue in range(3):
                secondary_dates(m, repeats, residue)
    for h in (10**11, 10**11+1):
        for width in (1, 23, 101):
            for copies in (1, 3):
                for rounding in range(3):
                    half_row_seeds(h, width, copies, rounding)
    grouped = 0
    for h in (10**11, 10**11+1):
        for k in (1, 7, 8, 19):
            for deficit in (1, 37):
                for rounding in range(3):
                    grouped_half_row_seeds(h, k, deficit, rounding)
                    grouped += 1
    for t in range(4, 41):
        density_example(t)
    print("Physical calendars:", dict(tested), "total", sum(tested.values()))
    print("12 further calendars checked on all secondary, helper, and other sparse dates")
    print("36 half-row calendars verified with all four seed words and compact tails")
    print(f"{grouped} grouped half-row calendars verified with stable guards and tail visits")
    print("1600 residue identities and 37 unit-density examples verified")


if __name__ == "__main__":
    main()
