"""3-Visits with m equal periods D and two exceptional labels A and B."""

from check_upper_deadline import two_period_word
from second_minimum import construct_second_minimum
from verify_theorems import verify_schedule


def construct(D, m, a, b):
    """Return a word for the deadlines [a, b] + [D] * m, with a <= b."""
    if min(D, a, b) < 1 or m < 0 or a > b:
        raise ValueError("expected positive deadlines, nonnegative m and a <= b")
    r = D - m
    if r * a * b < D * (a + b):
        raise ValueError("density exceeds one")
    deadlines = [a, b] + [D] * m
    if a == b:
        return two_period_word(deadlines)
    if r >= 6:
        return [0, 1] * 3 + list(range(2, m + 2)) * 3
    if b >= m + 1:
        return construct_second_minimum(deadlines)

    if r == 3:
        y = 1 + D - a
        z = y + D - b
        early = (1, y, D + 1)
        late = (z, D + y, D + z)
        holes = {1, y, z}
    elif r == 4:
        z = max(4, D + 1 - b)
        early = (1, 2, 3)
        late = (z, D + 1, D + 2)
        holes = {1, 2, 3, z}
    else:
        assert r == 5
        u = max(4, D + 1 - 2 * b)
        v = max(u + 1, D + 1 - b)
        early = (1, 2, 3)
        late = (u, v, D + 1)
        holes = {1, 2, 3, u, v}

    assert len(holes) == r
    calendar = dict.fromkeys(early, 0) | dict.fromkeys(late, 1)
    word = []
    for offset in (0, D, 2 * D):
        label = 2
        for phase in range(1, D + 1):
            if phase not in holes:
                word.append(label)
                label += 1
            elif offset + phase in calendar:
                word.append(calendar[offset + phase])
    return word


def check():
    tested = 0
    # In each slice (D,m,a), test the smallest viable b, including b beyond 3D.
    for D in range(1, 61):
        for r in range(1, min(8, D) + 1):
            m = D - r
            for a in range(2, 3 * D + 2):
                if r * a <= D:
                    continue
                room = r * a - D
                first = max(a, (D * a + room - 1) // room)
                for b in {first, first + 1, max(m, first), max(m + 1, first)}:
                    verify_schedule(3, [a, b] + [D] * m, construct(D, m, a, b))
                    tested += 1
    print(f"Verified {tested:,} schedules.")


if __name__ == "__main__":
    check()
