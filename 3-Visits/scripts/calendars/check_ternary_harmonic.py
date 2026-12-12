"""Construct 3-Visits words for two groups with periods g±1 and 3g±1."""
from fractions import Fraction
from math import lcm
from random import Random

from second_minimum import construct_second_minimum
from verify_theorems import construct_3visits_dmin_n_minus_1, verify_schedule


def construct(g, short, long):
    """Return task indices in visitation order; short tasks are numbered first."""
    if g < 1 or any(d < 1 or abs(d - g) > 1 for d in short):
        raise ValueError("short deadlines must be positive and within one of g")
    if any(abs(d - 3 * g) > 1 for d in long):
        raise ValueError("long deadlines must be within one of 3g")
    d = list(short) + list(long)
    if sum(Fraction(1, x) for x in d) > 1:
        raise ValueError("density exceeds one")
    m = len(short)
    if m <= 1 or not long:
        return construct_second_minimum(d)
    ordered = sorted(range(m, len(d)), key=d.__getitem__)
    if 3 * m + len(long) < 3 * g:
        return list(range(m)) * 3 + ordered * 3

    by_period = sorted(range(m), key=d.__getitem__)
    eligible = [i for i in by_period if d[i] == g + 1]
    for k in range(min(3, len(eligible)) + 1):
        reserved = eligible[:k]
        rest = [i for i in by_period if i not in reserved]
        tight = [d[i] - k for i in rest]
        if not tight or tight[0] >= len(rest):
            prefix = rest * 3
        elif (tight[0] >= max(1, len(rest) - 1)
              and sum(Fraction(1, e) for e in tight) <= 1):
            prefix = [rest[i] for i in construct_3visits_dmin_n_minus_1(tight)]
        else:
            continue
        free = prefix + ordered * 3
        word = []
        stride = g + 1 - k
        for block in range(3):
            word.extend(free[block * stride:(block + 1) * stride])
            word.extend(reserved)
        word.extend(free[3 * stride:])
        # For the small finite cases try every choice of the number of
        # reserved tasks; a word is accepted only after checking its dates.
        last = [0] * len(d)
        for day, i in enumerate(word, 1):
            if day - last[i] > d[i]:
                break
            last[i] = day
        else:
            return word
    raise AssertionError(("no schedule", g, d))


def check_examples():
    # Only the band 3g <= 3m+ell <= 3g+2 needs a finite proof. Cross-check
    # g=10,11,12 as well, where the unrestricted argument already applies.
    total = 0
    for g in range(1, 13):
        periods = [g - 1, g, g + 1, 3 * g - 1, 3 * g, 3 * g + 1]
        scale = lcm(*(d for d in periods if d > 0))
        for m in range(g + 1):
            for q in range((m if g > 1 else 0) + 1):
                for p in range(m - q + 1):
                    short = [g + 1] * p + [g - 1] * q + [g] * (m - p - q)
                    short_weight = sum(scale // d for d in short)
                    for ell in range(max(1, 3 * g - 3 * m), 3 * g + 3 - 3 * m):
                        for low in range(ell + 1):
                            for high in range(ell - low + 1):
                                mid = ell - low - high
                                weight = (low * (scale // (3 * g - 1))
                                          + mid * (scale // (3 * g))
                                          + high * (scale // (3 * g + 1)))
                                if short_weight + weight > scale:
                                    continue
                                long = [3 * g + 1] * high + [3 * g - 1] * low + [3 * g] * mid
                                verify_schedule(3, short + long, construct(g, short, long))
                                total += 1
    rng = Random(123)
    large = 0
    for _ in range(1600):
        g = rng.randint(13, 260)
        m = rng.randint(1, g)
        ell = 3 * (g - m) + rng.choice((-2, -1, 0, 1, 2))
        if ell < 1:
            continue
        q = rng.randrange(m + 1)
        p = rng.randrange(m - q + 1)
        low = rng.randrange(ell + 1)
        high = rng.randrange(ell - low + 1)
        short = [g - 1] * q + [g] * (m - q - p) + [g + 1] * p
        long = [3 * g - 1] * low + [3 * g] * (ell - low - high) + [3 * g + 1] * high
        if sum(Fraction(1, d) for d in short + long) <= 1:
            rng.shuffle(short)
            rng.shuffle(long)
            verify_schedule(3, short + long, construct(g, short, long))
            large += 1
    print(f"Verified {total} finite-band schedules and {large} larger schedules.")


if __name__ == "__main__":
    check_examples()
