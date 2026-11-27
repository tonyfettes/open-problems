"""Witnesses for d - 3 short tasks, four long tasks, and one exceptional task."""

from check_upper_deadline import two_period_word
from verify_theorems import verify_schedule


# Labels start at 0, in the order short tasks, four long tasks, exceptional task.
SEEDS = {
    (6, 9, 10): "000512364712513264775364",
    (6, 10, 7): "111420735620473620547563",
    (5, 8, 9): "112301546023045463265",
}


def expand(seed, d):
    width, _, _ = seed
    word = list(map(int, SEEDS[seed]))
    common = width - 3
    added = d - width
    def embed(t):
        return (t * d + width - 1) // width
    events = [(embed(t), label if label < common else label + added)
              for t, label in enumerate(word, 1)]
    reserved = {embed(c) for c in range(1, width + 1)}
    columns = [c for c in range(1, d + 1) if c not in reserved]
    for label, c in enumerate(columns, common):
        events.extend((row * d + c, label) for row in range(3))
    assert len({day for day, _ in events}) == len(events)
    return [label for _, label in sorted(events)]


def from_rows(d, columns, word, *, alphabet="BCDFX"):
    other = [c for c in range(1, d + 1) if c not in columns]
    common = {c: i for i, c in enumerate(other)}
    letters = {c: len(common) + j for j, c in enumerate(alphabet)}
    result = []
    sequence = iter(word)
    for _ in range(3):
        for c in range(1, d + 1):
            result.append(common[c] if c in common else letters[next(sequence)])
    result.extend(letters[c] for c in sequence)
    return result


def construct(d, f, e):
    m = d - 3
    ds = [d] * m + [f] * 4 + [e]
    if d == 3 or f == 2*d:
        if d == 3:
            return two_period_word(ds)
        return two_period_word([d] * m + [f] * 4 + [d]) if e >= d else None
    if 2*f < 3*d:
        return two_period_word(ds[:-1]) + [m + 4] * 3
    if f > 2*d:
        return from_rows(d, (1, 2, 3), "XXX" "BCD" "FBC" "DFBCDF")
    a = 2*d - f
    if 4*a + 1 <= d:
        return from_rows(d, (a+1, 2*a+1, 3*a+1), "XBC" "DXF" "BCX" "DFBCDF")
    if d >= 6:
        seed = (6, 9, 10) if 3*f <= 5*d else (6, 10, 7)
        return expand(seed, d)
    if d == 5:
        assert f == 8
        return expand((5, 8, 9), 5)
    # The only remaining width is d=4; the long class then has two exceptions.
    from check_two_exceptional_tasks import construct as two_exceptions
    other = [d, e]
    ordered = sorted(range(2), key=other.__getitem__)
    word = two_exceptions(f, 4, *(other[i] for i in ordered))
    relabel = [[0, 5][i] for i in ordered] + [1, 2, 3, 4]
    return [relabel[t] for t in word]


def check():
    for (d, f, e), word in SEEDS.items():
        verify_schedule(3, [d]*(d-3) + [f]*4 + [e], list(map(int, word)))
    count = 0
    for d in range(3, 101):
        for f in range(d, 4*d + 1):
            den = 3*f - 4*d
            if den <= 0:
                continue
            e = (d*f + den-1) // den
            word = construct(d, f, e)
            verify_schedule(3, [d]*(d-3) + [f]*4 + [e], word)
            count += 1
    print(f"Verified three seed words and {count} profiles at the tightest deadline.")


if __name__ == "__main__":
    check()
