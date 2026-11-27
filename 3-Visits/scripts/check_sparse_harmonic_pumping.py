"""Check the finite balanced h:2h frontier and construct lifted schedules."""

from fractions import Fraction
from itertools import combinations_with_replacement
from random import Random

from check_prefix_subtrees import valid
from check_upper_deadline import two_period_word
from second_minimum import construct_second_minimum


def lift(word, h, periods, offsets, new_period):
    """Add one column and new_period new labels. Return None if no cut works."""
    possible = set(range(1, h + 1))
    last = [0] * len(periods)
    for day, t in enumerate(word, 1):
        p = periods[t]
        # Shorter gaps with unit spare room can also tolerate p+1 insertions.
        if day - last[t] > p * h:
            for tail in range(last[t] + p * h + 1, day + 1):
                c = 1 + (tail - 1) % h
                extra = (day - c) // h - (last[t] - c) // h
                if day - last[t] + extra > p * (h + 1) + offsets[t]:
                    possible.discard(c)
        last[t] = day
    if not possible:
        return None
    c = min(possible)
    events = {}
    for day, t in enumerate(word, 1):
        events[day + (day + h - c) // h] = t
    for j in range(3 * new_period):
        day = c + j * (h + 1)
        assert day not in events
        events[day] = len(periods) + j % new_period
    return [t for _, t in sorted(events.items())]


def repair_clock(ds, initial):
    """Try swaps of visits of labels with a violated gap. All outputs are checked."""
    rng = Random(134)
    best, lowest = initial, 3 * len(ds) ** 2 + 1

    def positions(word):
        result = [[] for _ in ds]
        for day, t in enumerate(word, 1):
            result[t].append(day)
        return result

    def excess(days, d):
        a, b, c = days
        return max(0, a-d) + max(0, b-a-d) + max(0, c-b-d)

    for _ in range(18):
        word = initial.copy()
        hits = positions(word)
        loss = [excess(days, d) for days, d in zip(hits, ds)]
        for step in range(3500):
            total = sum(loss)
            if not total:
                return word
            if total < lowest:
                best, lowest = word.copy(), total
            if step == 1000:
                word = best.copy()
                hits = positions(word)
                loss = [excess(days, d) for days, d in zip(hits, ds)]
            t = rng.choice([i for i, cost in enumerate(loss) if cost])
            a = rng.choice(hits[t])
            b = rng.randrange(1, len(word)+1)
            if rng.random() < .8:
                b = min(len(word), max(1, a + rng.randint(-3, 3)))
            u = word[b-1]
            if t == u:
                continue
            new_t = sorted([x for x in hits[t] if x != a] + [b])
            new_u = sorted([x for x in hits[u] if x != b] + [a])
            cost_t, cost_u = excess(new_t, ds[t]), excess(new_u, ds[u])
            delta = cost_t + cost_u - loss[t] - loss[u]
            temperature = .08 / (1 + step % 1000 / 200)
            if delta <= 0 or (delta <= 2 and rng.random() < temperature**delta):
                word[a-1], word[b-1] = word[b-1], word[a-1]
                hits[t], hits[u] = new_t, new_u
                loss[t], loss[u] = cost_t, cost_u
    return None


def seed_word(ds, *, repair=True):
    """Try a sorted clock, earliest-deadline priorities, and local repair."""
    clock = two_period_word(ds)
    if valid(ds, clock):
        return clock
    ids = sorted(range(len(ds)), key=ds.__getitem__)
    n = len(ids)
    for head in range(min(4, n) + 1):
        for sign in (-1, 1):
            for prefer_more in (-1, 1):
                last = [0] * n
                visits = [0] * n
                word = [t for t in ids[:head] for _ in range(3)]
                for t in ids[:head]:
                    visits[t] = 3
                for day in range(len(word) + 1, 3 * n + 1):
                    t = min((t for t in ids if visits[t] < 3),
                            key=lambda t: (last[t] + ds[t], prefer_more * visits[t], sign * t))
                    if day > last[t] + ds[t]:
                        break
                    last[t] = day
                    visits[t] += 1
                    word.append(t)
                if valid(ds, word):
                    return word
    return repair_clock(ds, clock) if repair else None


def smaller_seed(h, m, pattern, guaranteed):
    """Build from a smaller schedule, which may itself have density above one."""
    k = len(pattern)
    a = sum(p == 1 for p, s in pattern)
    b = k - a
    x, y = m - a, 2*(h-m) - b
    start = max(guaranteed, a+(b+1)//2, max((p-s)//p for p, s in pattern))
    if start >= h:
        return None
    for old_x in range(min(x, start-a-(b+1)//2) + 1):
        old_y = 2 * (start - a - old_x) - b
        if not 0 <= old_y <= y:
            continue
        periods = [p for p, s in pattern] + [1]*old_x + [2]*old_y
        offsets = [s for p, s in pattern] + [0]*(old_x+old_y)
        ds = [p*start+s for p, s in zip(periods, offsets)]
        word = seed_word(ds)
        if word is None:
            continue
        labels = list(range(k+old_x)) + list(range(k+x, k+x+old_y))
        now = start
        for p, added in ((1, range(k+old_x, k+x)), (2, range(k+x+old_y, k+x+y, 2))):
            for first in added:
                word = lift(word, now, periods, offsets, p)
                assert word is not None
                labels.extend(range(first, first+p))
                periods.extend([p]*p)
                offsets.extend([0]*p)
                now += 1
        return [labels[t] for t in word]
    return None


def check(width, max_exceptions):
    choices = [(p, s) for p in (1, 2) for s in range(-width, width + 1) if s]
    checked = 0
    lifted = 0
    missing = []
    for k in range(1, max_exceptions + 1):
        for pattern in combinations_with_replacement(choices, k):
            if all(s > 0 for p, s in pattern):
                continue  # The unperturbed two-period schedule applies.
            gain = sum(Fraction(s, p * p) for p, s in pattern)
            if gain <= 0:
                continue  # No balanced instance has density at most one.
            a = sum(p == 1 for p, s in pattern)
            b = k - a
            minimum = a + (b + 1) // 2
            while (any(p * minimum + s < 1 for p, s in pattern)
                   or sum(Fraction(s*s, p*p*(p*minimum+s)) for p, s in pattern) > gain):
                minimum += 1
            guaranteed = 1 + 3 * sum(max(0, s) for _, s in pattern)
            boundary = max(minimum, guaranteed)
            previous = {}
            for h in range(minimum, boundary + 1):
                current = {}
                for m in range(a, h - (b + 1) // 2 + 1):
                    x, y = m - a, 2 * (h - m) - b
                    periods = [p for p, s in pattern] + [1] * x + [2] * y
                    offsets = [s for p, s in pattern] + [0] * (x + y)
                    ds = [p*h+s for p, s in zip(periods, offsets)]
                    word = None
                    for p, old_m in ((1, m-1), (2, m)):
                        if old_m not in previous:
                            continue
                        old_word, old_p, old_s = previous[old_m]
                        word = lift(old_word, h-1, old_p, old_s, p)
                        if word is not None:
                            if p == 1:
                                # The new ordinary short precedes the old ordinary longs.
                                new = k + x - 1
                                word = [new if t == len(old_p) else t + (t >= new) for t in word]
                            lifted += 1
                            break
                    if word is None and (len(ds) < 2 or sorted(ds)[1] >= len(ds)-1):
                        word = construct_second_minimum(ds)
                    if word is None:
                        word = seed_word(ds)
                    if word is None:
                        word = smaller_seed(h, m, pattern, guaranteed)
                    if word is None:
                        missing.append((h, m, pattern))
                    else:
                        assert valid(ds, word), (h, m, pattern)
                        current[m] = word, periods, offsets
                    checked += 1
                previous = current
    print(f"W={width}, k<={max_exceptions}: {checked} frontier instances, "
          f"{lifted} lifted words, {len(missing)} without a witness.")
    return missing


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, nargs="?", default=2)
    parser.add_argument("exceptions", type=int, nargs="?", default=2)
    args = parser.parse_args()
    failures = check(args.width, args.exceptions)
    if failures:
        raise SystemExit(f"First missing witness: {failures[0]}")
