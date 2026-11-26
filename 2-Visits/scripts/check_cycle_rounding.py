"""Cross-check the chord construction and the complete three-deadline solver."""
from itertools import combinations_with_replacement, permutations
from math import gcd
from random import Random

from cycle_rounding import meets, quota_matching, round_cycle, schedule, score
from two_visits import valid


def date_profiles(days):
    """All perfect pairings of the original unpartitioned dates."""
    if not days:
        yield ()
        return
    first, *remaining = days
    for i, second in enumerate(remaining):
        need = max(first, second-first)
        for rest in date_profiles(remaining[:i]+remaining[i+1:]):
            yield tuple(sorted((need, *rest)))


def check_schedules():
    tested = feasible = 0
    for n in range(1, 7):
        profiles = set(date_profiles(range(1, 2*n+1)))
        for deadlines in combinations_with_replacement(range(1, 2*n+1), n):
            if len(set(deadlines)) > 3:
                continue
            expected = any(all(v <= d for v, d in zip(profile, deadlines)) for profile in profiles)
            word = schedule(deadlines)
            assert (word is not None) == expected, deadlines
            assert word is None or valid(deadlines, word), (deadlines, word)
            tested += 1
            feasible += expected
    print(f"original date pairings agree on {tested} inputs, {feasible} schedulable")


def assert_rounding(left, right, goal):
    matching = round_cycle(left, right, goal)
    assert meets(score(matching), goal)
    assert sorted(column for column, _ in matching) == list(range(len(left)))
    # Independent admissibility check on the smallest prefix board containing both inputs.
    for (column, grade), old, new in zip(matching, left, right):
        assert any(column <= bound and grade >= label for bound, label in (old, new))
    return matching


def check_density_one_example():
    periods = (15, 18, 20)
    deadlines = [15]*5 + [18]*3 + [20]*10
    outside = (1, 2, 29, 30, 31, 32, 26, 27, 35, 36, 28, 33, 34)
    examples = [((21, 22, 23, 24, 25), (4, 10)),
                ((23, 24, 25, 21, 22), (6, 7)),
                ((23, 22, 24, 21, 25), (5, 8))]
    for arc, expected in examples:
        pairs = list(zip(range(3, 21), arc+outside))
        ranked = sorted((next(g for g,d in enumerate(periods) if max(p, t-p) <= d), p, t)
                        for p, t in pairs)
        assert score([(t, g) for g, p, t in ranked]) == expected
        if expected == (5, 8):
            word = [-1]*36
            for task, (_, p, t) in enumerate(ranked):
                word[p-1] = word[t-1] = task
            assert valid(deadlines, word)
    print("density-one 10-cycle checked against the full 18-task schedule")


def check_twelve_cycle():
    days = (0, 1, 4, 5, 3, 2)
    left = list(zip(days, [1]*6))
    right = list(zip(days[1:]+days[:1], [2]*3+[0]*3))
    grades = [[min([label for bound, label in (old, new) if j <= bound]+[3])
               for j in range(6)] for old, new in zip(left, right)]
    goal = (1, 5)
    counts = set()
    for columns in permutations(range(6)):
        edges = [(j, grades[i][j]) for i, j in enumerate(columns)]
        if any(label == 3 for _, label in edges) or not meets(score(edges), goal):
            continue
        counts.add(sum(j not in (old[0], new[0]) for j, old, new in zip(columns, left, right)))
    assert min(counts) == 2
    assert_rounding(left, right, goal)
    assert meets(score(quota_matching(grades, goal)), goal)
    print("12-cycle checked on all 720 permutations, minimum two chords")


def check_long_cycles():
    rng = Random(407)
    primitive = nonprimitive = 0
    sizes = set()
    for _ in range(6500):
        n = rng.randrange(4, 72)
        columns = list(range(n))
        rng.shuffle(columns)
        left, right = [], []
        for i, j in enumerate(columns):
            k = columns[(i+1) % n]
            if rng.randrange(4):
                old, new = 1, (2 if j < k else 0)
            else:
                old, new = sorted(rng.choices(range(3), k=2), reverse=j > k)
            left.append((j, old))
            right.append((k, new))
        a, b = score(left), score(right)
        rise, fall = b[0]-a[0], a[1]-b[1]
        if min(rise, fall) < 2:
            continue
        x = rng.randrange(a[0]+1, b[0])
        k = a[1]-((x-a[0])*fall+rise-1)//rise
        if k <= b[1]:
            continue
        assert_rounding(left, right, (x, k))
        sizes.add(n)
        if gcd(rise, fall) == 1:
            primitive += 1
        else:
            nonprimitive += 1
    print(f"rounded {primitive} primitive and {nonprimitive} nonprimitive segments, "
          f"{min(sizes)} to {max(sizes)} rows")


if __name__ == "__main__":
    check_density_one_example()
    check_twelve_cycle()
    check_long_cycles()
    check_schedules()
