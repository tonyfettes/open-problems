"""Construct 3-Visits words for m deadlines g and remaining deadlines 2g-1, 2g, 2g+1."""
import argparse

from check_upper_deadline import construct as upper_deadline_word


def construct(g, m, long_deadlines):
    """Return zero-based task indices, with the m short tasks numbered first."""
    if g < 1 or not 0 <= m <= g:
        raise ValueError("require g >= 1 and 0 <= m <= g")
    if any(abs(deadline - 2 * g) > 1 for deadline in long_deadlines):
        raise ValueError("long deadlines must be 2g-1, 2g, or 2g+1")
    low = 2 * g - 1
    high = 2 * g + 1
    scale = low * 2 * g * high
    load = m * (scale // g) + sum(scale // d for d in long_deadlines)
    if load > scale:
        raise ValueError("density exceeds one")

    ell = len(long_deadlines)
    short = list(range(m))
    if not ell:
        return short * 3
    if not m:
        if min(long_deadlines) >= ell:
            return list(range(ell)) * 3
        # Ell >= 2g and d_max <= 2g+1, hence d_max <= ell+1.
        return upper_deadline_word(long_deadlines)

    r = g - m
    long = list(range(m, m + ell))
    if ell < 2 * r:
        # Keep each short task's three visits; discard any unused calendar days.
        long_word = long * 3
        word = []
        for block in range(3):
            word.extend(short)
            word.extend(long_word[block * r:(block + 1) * r])
        return word + long_word[3 * r:]

    assert ell == 2 * r
    long.sort(key=lambda i: long_deadlines[i - m])
    b, a = long[:r], long[r:]
    return short + a + short + b + short + a + b + a + b


def verify(deadlines, word):
    assert len(word) == 3 * len(deadlines)
    last = [0] * len(deadlines)
    count = [0] * len(deadlines)
    for t, job in enumerate(word, 1):
        assert 0 <= job < len(deadlines)
        assert t - last[job] <= deadlines[job], (deadlines, word, job, t)
        last[job] = t
        count[job] += 1
    assert all(visits == 3 for visits in count)


def check_examples():
    # The enumerator uses cross-multiplied density independent of the
    # constructor's common-denominator check. It does not assume ell <= 2r.
    count = 0
    positive = 0
    for g in range(1, 18):
        low, high = 2 * g - 1, 2 * g + 1
        limit = low * 2 * g * high
        for m in range(g + 1):
            for fewer in range(high + 1):
                for equal in range(high - fewer + 1):
                    for more in range(high - fewer - equal + 1):
                        load = (2 * m * low * high + fewer * 2 * g * high
                                + equal * low * high + more * low * 2 * g)
                        if load > limit:
                            continue
                        # Supply true input labels in non-sorted order.
                        long = [high] * more + [low] * fewer + [2 * g] * equal
                        verify([g] * m + long, construct(g, m, long))
                        count += 1
                        if m and long:
                            positive += 1
    print(f"Verified {count} multisets, including {positive} with both groups present.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("g", type=int, nargs="?")
    parser.add_argument("m", type=int, nargs="?")
    parser.add_argument("long_deadlines", type=int, nargs="*")
    args = parser.parse_args()
    if args.g is None and args.m is None:
        check_examples()
    elif args.m is None:
        parser.error("supply both g and m")
    else:
        print(*construct(args.g, args.m, args.long_deadlines))
