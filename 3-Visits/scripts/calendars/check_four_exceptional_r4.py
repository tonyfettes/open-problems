"""Four ordinary spare columns when exactly two exceptions lie on each side."""

from fractions import Fraction
from functools import cache
from itertools import product

from check_sparse_harmonic_pumping import seed_word
from verify_theorems import verify_schedule


@cache
def small_word(d, a, b, c, e):
    deadlines = [d] * (d - 4) + [a, b, c, e]
    word = seed_word(deadlines)
    assert word is not None, deadlines
    verify_schedule(3, deadlines, word)
    return word


@cache
def pumping_seed(A, B, C, E):
    h = 19
    word = small_word(h, h - A, h - B, h + C, h + E)
    for p in range(1, h + 1):
        last = [0] * h
        for t, label in enumerate(word, 1):
            s = last[label]
            if (t - p) // h - (s - p) // h > 1:
                break
            last[label] = t
        else:
            return word, p
    raise AssertionError((A, B, C, E))


def construct(d, a, b, c, e):
    if not (d >= 4 and 1 <= a <= b < d < c <= e):
        raise ValueError("expected four jobs on opposite sides of the common period")
    if sum(Fraction(1, t) for t in (a, b, c, e)) > Fraction(4, d):
        raise ValueError("density exceeds one")
    m = d - 4
    A, B, C, E = d - a, d - b, c - d, e - d
    if b < 4:
        # Here 2/b < 4/d implies d <= 5. Capping at the word length is exact.
        return small_word(d, a, b, min(c, 3 * d), min(e, 3 * d))
    if E >= 4:
        p = max(4, B + (2 if C == 1 else 1))
        middle = (2, 1, 1, 3) if C == 1 else (1, 2, 1, 3)
        rows = ((0, 0, 0, 1), middle, (2, 2, 3, 3))
        word = []
        for row in rows:
            marks = dict(zip((1, 2, 3, p), (m + label for label in row)))
            ordinary = iter(range(m))
            word.extend(marks[t] if t in marks else next(ordinary) for t in range(1, d + 1))
        return word
    if d <= 19:
        return small_word(d, a, b, c, e)
    word, p = pumping_seed(A, B, C, E)
    extra = d - 19
    extended = []
    for i, old in enumerate(word):
        if i % 19 + 1 == p:
            extended.extend(range(extra))
        extended.append(extra + old)
    return extended


def check():
    seeds = 0
    profiles = 0
    for A, B, C, E in product(range(1, 5), range(1, 5), range(1, 4), range(1, 4)):
        if B > A or C > E or A + B >= C + E:
            continue
        pumping_seed(A, B, C, E)
        seeds += 1
        for d in range(max(4, A + 1), 81):
            periods = [d-A, d-B, d+C, d+E]
            if sum(Fraction(1, t) for t in periods) > Fraction(4, d):
                continue
            verify_schedule(3, [d] * (d - 4) + periods, construct(d, *periods))
            profiles += 1
    assert seeds == 15
    for d in range(4, 30):
        for a in range(1, d):
            for b in range(a, d):
                for c in {d+1, d+2, d+3, 2*d, 3*d}:
                    room = Fraction(4, d) - sum(Fraction(1, t) for t in (a, b, c))
                    if room <= 0:
                        continue
                    e = max(d+4, c, -(-room.denominator // room.numerator))
                    periods = [a, b, c, e]
                    verify_schedule(3, [d] * (d - 4) + periods, construct(d, *periods))
                    profiles += 1
    print(f"Replayed {profiles} schedules and checked all {seeds} pumping seeds.")


if __name__ == "__main__":
    check()
