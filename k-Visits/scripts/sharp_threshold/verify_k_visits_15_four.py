"""Check the bounded minimum-four certificates and tail estimates at fifteen visits."""
from bisect import bisect_left
from fractions import Fraction
from math import ceil, lcm
from pathlib import Path
import json

from verify_k_visits_30 import require

CAP = Fraction(151, 174)
FOUR = Fraction(17, 20)
LIMIT = 64
QUOTA = 15


def finite_vector(word, n, quota=QUOTA, auxiliary=(65, 113)):
    labels = [chr(65 + i) for i in range(n + len(auxiliary))]
    require(set(word) == set(labels), "incorrect finite alphabet")
    gaps = []
    for label in labels:
        visits = [t for t, c in enumerate(word, 1) if c == label]
        require(len(visits) == quota, "incorrect finite quota")
        gaps.append(max(v - u for u, v in zip([0] + visits, visits)))
    require(all(gap <= d for gap, d in zip(gaps[n:], auxiliary)), "auxiliary deadline")
    return sorted(gaps[:n])


def check_small(n, words, *, cap=CAP, limit=LIMIT, quota=QUOTA, auxiliary=(65, 113)):
    # Each bit is a word whose sorted gaps pass this coordinate.
    rows = [[0] * (limit + 1) for _ in range(n)]
    for index, word in enumerate(words):
        for i, gap in enumerate(finite_vector(word, n, quota, auxiliary)):
            for d in range(gap, limit + 1):
                rows[i][d] |= 1 << index

    def visit(i, prev, used, candidates):
        left = n - i
        if used + Fraction(left, limit) > cap or used + Fraction(left, prev) <= FOUR:
            return
        if not left:
            require(candidates, "uncovered finite instance")
            return
        bounds = [max(prev, ceil(j / (cap - used - Fraction(left - j, limit))))
                  for j in range(1, left + 1)]
        if bounds[-1] > limit:
            return
        common = candidates
        for pos, lower in enumerate(bounds, i):
            common &= rows[pos][lower]
        if common:
            return
        upper = limit if used >= FOUR else min(limit, ceil(left / (FOUR - used)) - 1)
        for d in range(bounds[0], upper + 1):
            visit(i + 1, d, used + Fraction(1, d), candidates & rows[i][d])

    visit(1, 4, Fraction(1, 4), rows[0][4])


def power_bounds(word, limit=LIMIT):
    """A label supports folded period p when 16*p exceeds the returned bound."""
    labels = "ABCDEFGHI"
    require(set(word) == set(labels), "incorrect folded alphabet")
    result = []
    for label in labels:
        pos = [i for i, c in enumerate(word) if c == label]
        count = len(pos)
        threshold = 0
        for h in (1, 2, 4, 8, 16):
            gap = max(
                ((i + h) // count) * len(word) + pos[(i + h) % count] - start
                for i, start in enumerate(pos)
            )
            # If h*p <= limit, an original descendant needs its h-step gap <= ceil(h*p).
            threshold = max(threshold, min(limit, gap - 1) * (16 // h))
        result.append(threshold)
    return sorted(result)


def check_folded(words, *, density_cap=CAP, limit=LIMIT, exceptions=()):
    grid = sorted({Fraction(a, 2**s) for a in range(4, limit + 1) for s in range(5)
                   if 4 * 2**s <= a})
    denominator = lcm(*range(1, limit + 1), density_cap.denominator, FOUR.denominator)
    # Every reciprocal of a grid point, CAP and FOUR is integral in these units.
    mass = [denominator * p.denominator // p.numerator for p in grid]
    lower_potential = int(denominator * FOUR)
    cap = int(denominator * (density_cap - Fraction(1, limit)))
    rows = [[0] * len(grid) for _ in range(9)]
    for j, word in enumerate(words):
        for i, threshold in enumerate(power_bounds(word, limit)):
            for t, p in enumerate(grid):
                if 16 * p > threshold:
                    rows[i][t] |= 1 << j

    # Tighten the ninth period to the eighth, fixing their common grid index.
    exceptions = {tuple(grid.index(p) for p in vector) for vector in exceptions}
    for last, maximum in enumerate(grid):
        indices = [j for j in range(last + 1)
                   if grid[j].denominator == 1 or 2 * grid[j] >= maximum]
        negative_masses = [-mass[j] for j in indices]
        smallest = mass[last]

        def visit(i, previous, used, candidates, prefix):
            left = 7 - i
            if used + left * smallest > cap or used - left * negative_masses[previous] <= lower_potential:
                return
            if not left:
                require(candidates or prefix + (last, last) in exceptions, "uncovered folded vector")
                return
            bounds = []
            for j in range(1, left + 1):
                available = cap - used - (left - j) * smallest
                first_fitting = bisect_left(negative_masses, -(available // j))
                bounds.append(max(previous, first_fitting))
            if bounds[-1] >= len(indices):
                return
            common = candidates
            for pos, b in enumerate(bounds, i):
                common &= rows[pos][indices[b]]
            if common:
                return
            for z in range(bounds[0], len(indices)):
                if used - left * negative_masses[z] <= lower_potential:
                    break
                visit(i + 1, z, used - negative_masses[z], candidates & rows[i][indices[z]],
                      prefix + (indices[z],))

        visit(1, 0, mass[0] + smallest, rows[0][0] & rows[7][last] & rows[8][last], (0,))


def check_tail_bounds():
    r = CAP - FOUR
    require(r == Fraction(31, 1740), "tail density cap")
    require(ceil(2 / r) == 113 and ceil(3 / r) >= 151 and 1 / r > QUOTA,
            "bounded core tail padding")
    require(Fraction(32 * 113, 113 - 57) * (r - Fraction(1, 150)) < 1,
            "dyadic load below the split")
    require(Fraction(32 * 150, 150 - 57) * r < 1, "dyadic load above the split")


def verify_minimum_four():
    data = json.loads((Path(__file__).resolve().parents[2] / "data" / "sharp_threshold" / "k_visits_15_four.json").read_text())
    check_tail_bounds()
    for n in range(5, 9):
        check_small(n, data[str(n)])
    check_folded(data["folded"])


if __name__ == "__main__":
    verify_minimum_four()
    print("Verified minimum four at k = 15.")
