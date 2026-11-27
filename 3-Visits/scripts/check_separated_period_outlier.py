"""Three visits with bulk periods g, f >= 3g and one arbitrary deadline e."""

from check_upper_deadline import two_period_word
from second_minimum import construct_second_minimum
from verify_theorems import verify_schedule


def calendar(g, m, n, free, exception_dates):
    free = set(free)
    exception_dates = set(exception_dates)
    short = {residue: i for i, residue in enumerate(sorted(set(range(1, g + 1)) - free))}
    assert len(exception_dates) == 3 and len(short) == m
    dates = []
    long_visits = 0
    for day in range(1, max(max(exception_dates), 3 * g + 3 * n + 3) + 1):
        residue = (day - 1) % g + 1
        if day in exception_dates:
            assert day > 3 * g or residue in free
            dates.append(m + n)
        elif day <= 3 * g and residue in short:
            dates.append(short[residue])
        elif long_visits < 3 * n:
            dates.append(m + long_visits % n)
            long_visits += 1
    assert long_visits == 3 * n
    return dates


def construct(g, f, m, n, e):
    """Also accept g <= f < 3g whenever the balanced-calendar criterion holds."""
    if g < 1 or f < g or e < 1 or min(m, n) < 0:
        raise ValueError("invalid periods or counts")
    r = g - m
    if e * (r * f - n * g) < f * g:
        raise ValueError("density exceeds one")
    if not m or not n:
        return two_period_word([g] * m + [f] * n + [e])
    if n + 3 <= (f * r + g - 1) // g:
        free = [1 + j * g // r for j in range(r)]
        exception_dates = [1 + j * g // r for j in range(3)]
        return calendar(g, m, n, free, exception_dates)
    if f < 3 * g:
        raise ValueError("the remaining construction assumes f at least 3g")

    shorts = list(range(m))
    longs = list(range(m, m + n))
    x = m + n
    if e >= f:
        return shorts * 3 + (longs + [x]) * 3
    if 3 * m + n + 3 <= f:
        assert e >= m + 1
        return (shorts + [x]) * 3 + longs * 3

    # Exactly two early dates are available to X.
    assert e * 2 >= f and 3 * m + n + 2 == f
    last = f + 1
    middle = 1 + f // 2
    if r == 1:
        if f == 3 * g:
            assert n == 1
            return construct_second_minimum([g] * m + [f] * n + [e])
        assert f == 3 * g + 1 and n == 2 and e >= 2 * g
        middle = 1 + 2 * g
    free = {1, 1 + (middle - 1) % g}
    free.update(sorted(set(range(1, g + 1)) - free)[:r - len(free)])
    assert len(free) == r
    return calendar(g, m, n, free, [1, middle, last])


def check():
    count = 0
    balanced = 0
    for g in range(2, 16):
        for m in range(1, g):
            r = g - m
            for f in range(g, 6 * g + 2):
                for n in range(1, (f * r - 1) // g + 1):
                    if f < 3 * g and n + 3 > (f * r + g - 1) // g:
                        continue
                    room = f * r - g * n
                    smallest = (g * f + room - 1) // room
                    trials = {smallest, f // 3, (f + 1) // 2, f - 1, f, f + 1}
                    for e in sorted(d for d in trials if d >= smallest):
                        ds = [g] * m + [f] * n + [e]
                        verify_schedule(3, ds, construct(g, f, m, n, e))
                        if f < 3 * g:
                            balanced += 1
                        else:
                            count += 1
    print("Verified separated / additional balanced profiles:", count, balanced)


if __name__ == "__main__":
    check()
