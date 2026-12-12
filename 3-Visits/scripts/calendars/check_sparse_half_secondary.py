"""Replay sparse-half calendars with prescribed X/Y dates and third-row delays."""

from collections import Counter
from fractions import Fraction

from check_sparse_slow_pair import check_days


def templates(kind, b, h):
    """Keys are ranks in the three active rows, before insertions and deletions."""
    first, middle, inserted, canceled = {}, {}, {}, set()
    tail, deadlines = [], {}

    def fast(label, left, right):
        # Two ghosts supply its first and second dates. Its third goes at the
        # beginning of the delay interval; cancel the X date at the other end.
        a, x = b * left // 100, b * right // 100
        first[x] = label
        middle[(a + x) // 2] = label
        inserted[a] = label
        canceled.add(x)
        deadlines[label] = (4 * h + 4) // 5

    if kind == "mixed gain":
        fast("fast", 10, 55)
        middle[29 * b // 100] = "open"
        inserted[61 * b // 100] = "open"
        tail.append("open")
        deadlines["open"] = (7 * h + 4) // 5
        middle[67 * b // 100] = "late"
        tail.extend(["late", "late"])
        deadlines["late"] = (7 * h + 3) // 4
    elif kind == "fast equality replacement":
        fast("first fast", 2, 44)
        fast("second fast", 32, 74)
    elif kind == "closed equality replacement":
        # Two 4h/3 labels would share one X. Opening both links replaces
        # that X by two distinct row-three insertions.
        for label, y, x in [("left", 27, 55), ("right", 30, 59)]:
            middle[y * b // 100] = label
            inserted[x * b // 100] = label
            tail.append(label)
            deadlines[label] = (4 * h + 2) // 3
    else:
        raise ValueError(kind)
    return first, middle, inserted, canceled, tail, deadlines


def verify_instance(dates, deadlines):
    multiplicities = Counter(deadlines.values())
    assert sum(Fraction(count, d) for d, count in multiplicities.items()) <= 1
    check_days(dates, deadlines)


def check_source(h, eps, q, k, kind, *, aligned=False):
    H = 2 * h + eps
    b = h - 2 * k + eps
    p = 2 * k - eps
    first, middle, inserted, canceled, tail, deadlines = templates(kind, b, h)
    forced = set(first) | set(middle) | set(inserted)
    sigma = 1 if kind == "mixed gain" else 2
    # Put a short task with a genuine deficit into a donor packet. Following
    # that packet, short slots protect Y returns after the extra tail dates.
    width = 3 + sigma
    weak_short = 2 * width
    guards = len(tail) + sigma + 2
    shorts = set(range(weak_short, weak_short + 1 + guards))
    assert not forced.intersection(range(weak_short + 1 + guards))
    # On the aligned examples every short after the donor packet has zero
    # nominal slack. Put these short dates before any third-row insertion.
    region = range(weak_short + 1 + guards, min(inserted)) if aligned else range(3 * b // 4, 4 * b // 5)
    for i in region:
        if len(shorts) == q - k:
            break
        if i not in forced:
            shorts.add(i)
    assert len(shorts) == q - k

    rows = [list(range(b)) for _ in range(4)]
    U = list(range(width))
    V = list(range(width, 2 * width))
    rows[1][:weak_short + 1] = U + [weak_short] + V
    rows[2][:weak_short + 1] = [weak_short] + U + V
    rows[3][:weak_short + 1] = rows[2][:weak_short + 1]

    # This long X advances on both I1->I3 and I3->I4. Row two holds
    # independent Y labels, so its order need not change in this packet.
    pos = 7 * b // 8
    target = pos + 6
    U, V = list(range(pos, pos + 3)), list(range(pos + 3, pos + 6))
    assert not (set(range(pos, target + 1)) & (shorts | forced))
    rows[2][pos:target + 1] = U + [target] + V
    rows[3][pos:target + 1] = [target] + U + V

    for i in range(b):
        if i in shorts:
            deadlines[("S", i)] = h - 3 if i == weak_short else h + 18
        else:
            if i not in first:
                deadlines[("X", i)] = H - 2*k + sigma - 3 if i == target else H + k
            if i not in middle:
                deadlines[("Y", i)] = H + k
    A, P = [("A", j) for j in range(k)], [("P", j) for j in range(p)]
    for a in A:
        deadlines[a] = h
    for i, label in enumerate(P, 1):
        deadlines[label] = H - k + eps + i

    word = A * 3
    for token in rows[0]:
        word.append(("S", token) if token in shorts else first.get(token, ("X", token)))
    ordered_y = []
    early = 0
    for rank, token in enumerate(rows[1]):
        if token in shorts:
            word.append(("S", token))
        else:
            y = None if rank in middle else ("Y", token)
            ordered_y.append(y)
            word.append(middle.get(rank, y))
            if rank < weak_short + 1 + guards:
                early += 1
            else:
                assert rank + 1 - len(ordered_y) >= len(tail) + sigma
    assert len(ordered_y) == h - q - k + eps
    word.extend(P)
    assert len(word) == H + k
    delay = maximum = 0
    for rank, token in enumerate(rows[2]):
        if rank in inserted:
            word.append(inserted[rank])
            delay += 1
            maximum = max(maximum, delay)
        if rank in canceled:
            assert rank == token and rank in first
            delay -= 1
        else:
            word.append(("S", token) if token in shorts else ("X", token))
        assert 0 <= delay <= sigma
    assert maximum == sigma
    word.extend(ordered_y[:early])
    word.extend(tail)
    word.extend(ordered_y[early:])
    word.extend(P * 2)
    for token in rows[3]:
        word.append(None if token in shorts or token in first else ("X", token))
    word.extend(ordered_y)

    ghosts = len(first) + len(middle)
    real_longs = sum(isinstance(t, tuple) and t[0] in ("X", "Y", "P") for t in deadlines)
    assert H == real_longs + 2*q + ghosts
    if aligned:
        # Before removing one ghost, both native bands and the exceptional
        # reciprocal charges attain the exact common density-one horizon.
        original = H + 1
        assert k == 1 and original % 30 == 0
        for label in deadlines:
            if isinstance(label, tuple):
                deadlines[label] = original//2 if label[0] in ("S", "A") else original
            elif kind == "fast equality replacement":
                deadlines[label] = 2*original//5
            else:
                assert kind == "closed equality replacement"
                deadlines[label] = 2*original//3
        assert sum(Fraction(c, d) for d, c in Counter(deadlines.values()).items()) == 1
    verify_instance(word, deadlines)


def check_third_prefix(h, eps, q, thirds):
    # H is the original nominal horizon; H0 is the one with the early
    # thirds removed. The odd row has an extra Y after the short packets.
    H0 = 2*h + eps
    H = H0 + 3*thirds
    rows = [list(range(h)) for _ in range(4)]
    width = 3
    short = 2*width
    U, V = list(range(width)), list(range(width, 2*width))
    rows[1][:short+1] = U + [short] + V
    rows[2][:short+1] = [short] + U + V
    rows[3][:short+1] = rows[2][:short+1]
    shorts = set(range(short, short + q))
    deadlines = {}
    early = [("third", i) for i in range(thirds)]
    for label in early:
        deadlines[label] = (H + 2)//3 + 12
    for i in range(h):
        if i in shorts:
            deadlines["S", i] = h + eps - width if i == short else (H+1)//2
        else:
            deadlines["X", i] = H
            deadlines["Y", i] = H
    odd = [("odd", 0)] if eps else []
    if eps:
        deadlines[odd[0]] = H
    word = [label for label in early for _ in range(3)]
    word.extend(("S" if i in shorts else "X", i) for i in rows[0])
    word.extend(("S" if i in shorts else "Y", i) for i in rows[1])
    word.extend(odd)
    assert len(word) == H
    word.extend(("S" if i in shorts else "X", i) for i in rows[2])
    Y = [("Y", i) for i in rows[1] if i not in shorts] + odd
    word.extend(Y)
    word.extend(None if i in shorts else ("X", i) for i in rows[3])
    word.extend(Y)
    verify_instance(word, deadlines)


def main():
    checked = Counter()
    for h in (4000, 4001, 7000):
        for eps in (0, 1):
            for q in (35, 53):
                for kind in ("mixed gain", "fast equality replacement", "closed equality replacement"):
                    for k in (1, 2, 3):
                        check_source(h, eps, q, k, kind)
                        checked[kind] += 1
                for thirds in (1, 2, 4):
                    check_third_prefix(h, eps, q, thirds)
                    checked["early thirds"] += 1
    for h in (4004, 7004):
        for q in (35, 53):
            for kind in ("fast equality replacement", "closed equality replacement"):
                check_source(h, 1, q, 1, kind, aligned=True)
                checked["exact density-one replacement"] += 1
    print(f"Verified {sum(checked.values())} physical and compacted calendars: {dict(checked)}")


if __name__ == "__main__":
    main()
