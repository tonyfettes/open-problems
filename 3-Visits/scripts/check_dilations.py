"""Verify the lane construction and the primitive three-deadline family."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm


def prime_powers(number):
    powers = {}
    prime = 2
    while prime * prime <= number:
        while number % prime == 0:
            powers[prime] = powers.get(prime, 1) * prime
            number //= prime
        prime += 1
    if number > 1:
        powers[number] = number
    return powers


def split_lanes(periods, counts):
    """Return mixed lanes (i,j,q,c) using c of q residues for i, and pure lanes."""
    groups = defaultdict(list)
    for i, d in enumerate(periods):
        for prime, power in prime_powers(d).items():
            groups[prime].append((power, i))

    remaining = list(counts)
    mixed = []
    for entries in groups.values():
        _, hub = max(entries)
        for q, i in entries:
            if i == hub:
                continue
            c = counts[i] * pow(periods[i] // q, -1, q) % q
            if c:
                mixed.append((i, hub, q, c))
                remaining[i] -= (periods[i] // q) * c
                remaining[hub] -= (periods[hub] // q) * (q - c)

    for count, d in zip(remaining, periods):
        assert count >= 0 and count % d == 0
    pure = [count // d for count, d in zip(remaining, periods)]
    return mixed, pure


def check_lanes(periods, counts):
    mixed, pure = split_lanes(periods, counts)
    supplied = [d * k for d, k in zip(periods, pure)]
    for i, j, q, c in mixed:
        # Each selected residue modulo the base period labels one distinct task.
        left = [r for r in range(periods[i]) if r % q < c]
        right = [r for r in range(periods[j]) if r % q >= c]
        cycle = lcm(periods[i], periods[j])
        occupied = [0] * cycle
        for d, residues in [(periods[i], left), (periods[j], right)]:
            for first in residues:
                for day in range(first, cycle, d):
                    occupied[day] += 1
        assert all(load == 1 for load in occupied)
        supplied[i] += len(left)
        supplied[j] += len(right)
    assert supplied == list(counts)
    assert len(mixed) + sum(pure) == sum(Fraction(n, d) for n, d in zip(counts, periods))


def check_residues():
    verified = 0
    for size in range(1, 5):
        for periods in combinations(range(2, 10), size):
            all_powers = [prime_powers(d) for d in periods]
            primes = set().union(*all_powers)
            bound = sum(sum(p in ps for ps in all_powers) - 1 for p in primes)
            denominator = lcm(*periods)
            weights = [denominator // d for d in periods]
            for residue in product(*(range(d) for d in periods)):
                if sum(r * w for r, w in zip(residue, weights)) % denominator:
                    continue
                counts = [bound * d + r for d, r in zip(periods, residue)]
                check_lanes(periods, counts)
                verified += 1
    return verified


def check_retirement(t):
    periods = (8*t, 12*t+1, 24*t+2)
    counts = (4*t, 3*t, 6*t+1)
    assert gcd(periods[0], periods[1]) == 1
    assert sum(Fraction(n, d) for n, d in zip(counts, periods)) == 1
    visits = [[[] for _ in range(n)] for n in counts]
    used = [0, 0, 0]
    free = 0
    for day in range(1, 3 * max(periods) + 1):
        if day <= 3 * periods[0] and day % 2 == 0:
            group = 0
        else:
            free += 1
            group = 1 if free % 2 else 2
        row = visits[group][used[group] % counts[group]]
        if len(row) < 3:
            row.append(day)
        used[group] += 1
    for d, rows in zip(periods, visits):
        for dates in rows:
            assert len(dates) == 3
            assert max(b-a for a, b in zip([0] + dates, dates)) <= d


if __name__ == "__main__":
    print(check_residues(), "full-density residue vectors verified")
    parameters = [*range(1, 51), 101, 521]
    for parameter in parameters:
        check_retirement(parameter)
    print(len(parameters), "primitive schedules verified")
