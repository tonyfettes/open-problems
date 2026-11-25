"""Count overlapping scheduling rules by inequalities on three deadline classes."""
import argparse
import itertools
from collections import Counter
from math import lcm

from two_visits import target_cases


PAIRS = ((0, 1), (0, 2), (1, 2))


def geometry(deadlines, counts):
    """M[i] is the last task rank in group i. H[i] counts holes before its anchors."""
    a, b, c = deadlines
    x, y, z = counts
    n = x + y + z
    h3 = min(c, 2*n) - n
    h2 = min(b - x - y, h3)
    h1 = min(a - x, h2)
    return (x, x+y, n), (h1, h2, h3)


def ordered_mask(deadlines, ends, holes):
    """Bits ab, ac, bc indicate exactly which pairs obstruct ordered placement (rho <= 1)."""
    mask = 0
    for bit, (i, j) in enumerate(PAIRS):
        if holes[j] < ends[i] and ends[j] > deadlines[i] + holes[i]:
            mask |= 1 << bit
    return mask


def suffix_count(intervals, s):
    return sum(max(0, last - max(first, s) + 1) for first, last in intervals)


def rematch_possible(deadlines, ends, holes):
    """Interval Hall tests on runs of consecutive release dates; no schedule is built."""
    starts = (0, *ends[:-1])
    anchor_blocks = [(k + h + 1, end + h)
                     for k, end, h in zip(starts, ends, holes)]
    # Between two hole-count breakpoints, the kth free date is k + offset.
    free_runs = list(zip((0, *holes), (*holes, ends[-1]), (0, *ends)))
    release_runs = []
    for start, end, d in zip(starts, ends, deadlines):
        for left, right, offset in free_runs:
            lo, hi = max(start, left) + 1, min(end, right)
            if lo <= hi:
                release_runs.append((lo + offset - d, hi + offset - d))
        capacity = [(lo, min(hi, d)) for lo, hi in anchor_blocks if lo <= d]
        # Each suffix count is affine between a run start and a run end + 1.
        cuts = {v for lo, hi in release_runs + capacity for v in (lo, hi+1)}
        for s in cuts:
            if suffix_count(release_runs, s) > suffix_count(capacity, s):
                return False
    return True


def clock_obstruction(deadlines, counts):
    """Return a class and a task rank witnessing two simultaneous upward roundings."""
    for i, (d, m) in enumerate(zip(deadlines, counts)):
        base_gap = m
        tests = []
        last_rank = m
        for j, (other_d, other_m) in enumerate(zip(deadlines, counts)):
            if j == i:
                continue
            num = d * other_m
            full, remainder = divmod(num, other_d)
            base_gap += full
            if remainder == 0:
                break
            modulus = m * other_d
            tie = int(j > i)
            # For the higher rounded count to survive the finite event cutoff,
            # the count at the start of the interval has to be < 2*other_m-full.
            last_rank = min(last_rank, ((2*other_m-full)*modulus - 1 + tie) // num)
            tests.append((num, tie, modulus, modulus - m*remainder))
        if len(tests) != 2 or base_gap != d - 1:
            continue
        (p, e, m1, cut1), (q, f, m2, cut2) = tests
        for k in range(1, last_rank + 1):
            if (k*p-e) % m1 >= cut1 and (k*q-f) % m2 >= cut2:
                return i, k
    return None


def measured_domain(den):
    for periods, counts in target_cases(den):
        a, b, c = periods
        x, y, z = counts
        if a >= x+y+z-1:
            continue
        if (x+y)*c + z*a <= a*c or x*b + (y+z)*a <= a*b:
            continue
        yield periods, counts


def algebraic_region(periods, counts):
    """Sufficient conditions proved for density <= 1 on the normalized board."""
    a, b, c = periods
    x, y, z = counts
    n = sum(counts)
    if c >= 2*n or b <= c-z or a <= min(b-y, c-z-y):
        return "fixed class or loose tail"
    if x <= c-n or a+c >= 2*n:
        return "ordered short class"
    if b >= n:
        groups = (x + c-n - 1) // (c-n)
        donors = groups * (n-a)
        if donors <= z and donors+x <= a:
            return "two-round blocks"
    return "outside these criteria"


def count(den):
    overlaps = Counter()
    obstructions = Counter()
    regions = Counter()
    for periods, counts in measured_domain(den):
        ends, holes = geometry(periods, counts)
        mask = ordered_mask(periods, ends, holes)
        ordered = mask == 0
        rematch = ordered or rematch_possible(periods, ends, holes)
        clock = clock_obstruction(periods, counts) is None
        overlaps[ordered, rematch, clock] += 1
        obstructions[mask] += 1
        regions[algebraic_region(periods, counts)] += 1
    print("ordered rematch clock    instances")
    for key in sorted(overlaps, reverse=True):
        print(*(int(v) for v in key), overlaps[key])
    print("ordered obstruction masks (bits 1,2,4 = ab,ac,bc)", dict(sorted(obstructions.items())))
    print("density-one sufficient conditions applied in order", dict(regions))
    print("total", sum(overlaps.values()))


def cross_check():
    from two_visits import anchor_schedule, class_clock_schedule, valid
    checked = 0
    for n in range(3, 10):
        for x, split in itertools.combinations(range(1, n), 2):
            counts = (x, split-x, n-split)
            for periods in itertools.combinations(range(2, 2*n+3), 3):
                common = lcm(*periods)
                if sum(m*(common//d) for m, d in zip(counts, periods)) > common:
                    continue
                ds = [d for m, d in zip(counts, periods) for _ in range(m)]
                ends, holes = geometry(periods, counts)
                predicted = (ordered_mask(periods, ends, holes) == 0,
                             rematch_possible(periods, ends, holes),
                             clock_obstruction(periods, counts) is None)
                constructed = (anchor_schedule(ds, False) is not None,
                               anchor_schedule(ds, True) is not None,
                               valid(ds, class_clock_schedule(periods, counts)))
                if predicted != constructed:
                    raise AssertionError((periods, counts, predicted, constructed))
                checked += 1
    for scale in range(1, 10):
        periods = tuple(scale*d for d in (15, 18, 20))
        counts = tuple(scale*m for m in (5, 3, 10))
        ends, holes = geometry(periods, counts)
        if rematch_possible(periods, ends, holes):
            raise AssertionError("missing Hall obstruction")
        if scale % 2 and clock_obstruction(periods, counts) is None:
            raise AssertionError("missing simultaneous rounding")
        short = list(range(5*scale))
        medium = list(range(5*scale, 8*scale))
        long = list(range(8*scale, 18*scale))
        first, second = [], []
        for size in (2*scale, 2*scale, scale):
            first += long[:3*scale] + short[:size]
            second += short[:size] + long[:3*scale]
            del short[:size], long[:3*scale]
        tail = long + medium
        ds = [d for d, m in zip(periods, counts) for _ in range(m)]
        if not valid(ds, first + tail + second + tail):
            raise AssertionError("invalid block schedule")
    print(f"all three criteria agree on {checked} inputs; checked nine block schedules")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--denominator", type=int, default=100)
    parser.add_argument("--cross-check", action="store_true")
    args = parser.parse_args()
    if args.cross_check:
        cross_check()
    elif args.denominator >= 2:
        count(args.denominator)
    else:
        parser.error("denominator must be at least 2")
