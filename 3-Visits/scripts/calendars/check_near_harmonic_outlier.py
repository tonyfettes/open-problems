"""Construct three visits for two ordinary periods g, kg±1 and one arbitrary deadline."""

from check_separated_period_outlier import calendar, construct as separated_word
from check_upper_deadline import two_period_word
from second_minimum import construct_second_minimum
from verify_theorems import verify_schedule


def construct(g, k, sign, m, n, e):
    """Return labels in order, m shorts, n longs, then the exceptional label."""
    if sign not in (-1, 1) or k < 2 or min(g, e) < 1 or min(m, n) < 0:
        raise ValueError("invalid periods or counts")
    f = k * g + sign
    r = g - m
    deficit = k * r - n
    if e * (g * deficit + sign * r) < f * g:
        raise ValueError("density exceeds one")
    if not m or not n:
        return two_period_word([g] * m + [f] * n + [e])
    if f >= 3 * g or n + 3 <= (f * r + g - 1) // g:
        return separated_word(g, f, m, n, e)
    if n <= r:
        return construct_second_minimum([g] * m + [f] * n + [e])

    shorts = list(range(m))
    longs = list(range(m, m + n))
    x = m + n
    if k == 3:
        assert sign == -1
        if deficit == 1:
            return shorts * 3 + (longs + [x]) * 3
        assert deficit == 2
        if m == 1:
            return shorts * 3 + ([x] + longs) * 3
        last = f + 2
        middle = 1 + (last - 1) // 2
        free = {1, (middle - 1) % g + 1}
        forbidden = {2, g}
        assert len(free) <= r and free.isdisjoint(forbidden)
        free.update(sorted(set(range(1, g + 1)) - free - forbidden)[:r - len(free)])
        return calendar(g, m, n, free, [1, middle, last])

    if (sign, deficit) == (1, 0):
        return (shorts + longs[:r] + shorts + longs[r:] + shorts
                + ([x] + longs) * 2 + [x])
    if (sign, deficit) == (1, 1):
        u = min(m, e - g)
        p = g + 1 - u
        return calendar(g, m, n, [*range(1, r), p], [r - 1, g + p, 3 * g + 1])
    free = range(2, r + 2)
    if deficit == 2:
        if m == 1:
            return calendar(g, m, n, range(1, r + 1), [1, g + 1, 2 * g + r])
        return calendar(g, m, n, free, [2, g + 2 + (r - 1) // 2, 2 * g + r + 1])
    assert (sign, deficit) == (-1, 1)
    return calendar(g, m, n, free, [2 * g + r + 1, 3 * g + n + 1, 3 * g + 2 * n + 2])


def check():
    counts = {}
    for g in range(2, 26):
        for m in range(1, g):
            r = g - m
            for k in range(2, 9):
                for sign in (-1, 1):
                    f = k * g + sign
                    for n in range(1, k * r + 1):
                        num = g * (k * r - n) + sign * r
                        if num <= 0:
                            continue
                        e = (g * f + num - 1) // num
                        word = construct(g, k, sign, m, n, e)
                        verify_schedule(3, [g] * m + [f] * n + [e], word)
                        key = (k, sign)
                        counts[key] = counts.get(key, 0) + 1
    print("Verified", sum(counts.values()), "minimum-deadline profiles.")
    print("Counts by (k, sign):", counts)


if __name__ == "__main__":
    check()
