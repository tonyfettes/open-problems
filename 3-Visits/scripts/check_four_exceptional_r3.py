"""Replay the fixed calendar for four exceptions and deficiency three."""

from fractions import Fraction

from verify_theorems import verify_schedule


def construct(d, a, b, c, e):
    deadlines = [d] * (d - 3) + [a, b, c, e]
    assert 1 <= a <= b < d and b <= c <= e <= 3 * d
    q, z = 1 + d - a, 1 + 2 * d - a - b
    assert 1 < q < z <= d
    positions = {1: 0, q: 1, z: 2}
    reserved = [(0, 0, 1), (0, 1, 2), (1, 2, 3)]
    base = d - 3
    word = []
    for row in reserved:
        common = 0
        for col in range(1, d + 1):
            if col in positions:
                word.append(base + row[positions[col]])
            else:
                word.append(common)
                common += 1
        assert common == base
    word.extend(base + t for t in (2, 3, 3))
    verify_schedule(3, deadlines, word)
    return word


def check():
    count = 0
    for d in range(3, 51):
        for a in range(1, d):
            for b in range(a, d):
                for c in range(b, 3 * d + 1):
                    spare = 3*a*b*c - d*(a*b + a*c + b*c)
                    if spare <= 0:
                        continue
                    numerator = d*a*b*c
                    e = max(c, (numerator + spare - 1) // spare)
                    if e <= 3*d:
                        assert sum(Fraction(1, x) for x in (a, b, c, e)) <= Fraction(3, d)
                        construct(d, a, b, c, e)
                        count += 1
    print(f"Verified {count} compact schedules at the smallest admissible last deadline.")


if __name__ == '__main__':
    check()
