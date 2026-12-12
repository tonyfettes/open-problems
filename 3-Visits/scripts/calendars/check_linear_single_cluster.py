"""Three visits when all deadlines differ from the job count by at most n/2,000,000."""

from collections import Counter, defaultdict
from math import lcm
from random import Random

from check_one_long import one_long_word
from check_upper_deadline import construct as upper_deadline_word
from verify_theorems import verify_schedule


def round_debt(q):
    step = 1 << max(0, q.bit_length()-8)
    return ((q+step-1)//step)*step


def packet_rows(offsets):
    """Three rank permutations with geometric rounding of negative offsets."""
    negative, donors = defaultdict(list), defaultdict(list)
    neutral = []
    for i, slope in enumerate(offsets):
        if slope < 0:
            negative[round_debt(-slope)].append(i)
        elif slope > 0:
            donors[slope].append(i)
        else:
            neutral.append(i)
    if not negative:
        return [list(range(len(offsets))) for _ in range(3)]
    reserve = sum(negative)
    starts = {p: tasks[:reserve] for p, tasks in donors.items()}
    donors = {p: tasks[reserve:] for p, tasks in donors.items()}
    rows = [[], [], []]
    for q, jobs in sorted(negative.items()):
        for p, group in sorted(donors.items()):
            batches = min(len(jobs)//p, len(group)//q)
            if not batches:
                continue
            previous = [starts[p].pop() for _ in range(q)]
            rows[0].extend(previous)
            rows[1].extend(previous)
            for _ in range(batches):
                positive = [group.pop() for _ in range(q)]
                fast = [jobs.pop() for _ in range(p)]
                rows[0].extend(positive+fast)
                rows[1].extend(fast+positive)
                rows[2].extend(fast+previous)
                previous = positive
            rows[2].extend(previous)
    available = [i for group in donors.values() for i in group]
    if len(available) < 2*sum(q*len(jobs) for q, jobs in negative.items()):
        raise ValueError("packet repair needs more donor tasks")
    for q, jobs in negative.items():
        for i in jobs:
            a = [available.pop() for _ in range(q)]
            b = [available.pop() for _ in range(q)]
            rows[0].extend(a+b+[i])
            rows[1].extend(a+[i]+b)
            rows[2].extend([i]+a+b)
    tail = available+neutral+[i for group in starts.values() for i in group]
    for row in rows:
        row.extend(tail)
    return rows


def frame_scale(offsets):
    counts = Counter(offsets)
    high = sum(counts.values())
    # Only positive shifts at least 2t can be used as strong guards.
    high -= sum(v for s, v in counts.items() if s < 2)
    k = 0
    for t in range(1, max(offsets)//2+1):
        if high < 3*t:
            break
        k = t
        high -= counts[2*t]+counts[2*t+1]
    return k


def construct(deadlines):
    n = len(deadlines)
    if not n or min(deadlines) < 1:
        raise ValueError("positive deadlines and a nonempty input required")
    common = lcm(*set(deadlines))
    if sum(common//d for d in deadlines) > common:
        raise ValueError("density exceeds one")
    offsets = [d-n for d in deadlines]
    if min(offsets) >= 0:
        return list(range(n))*3
    if max(offsets) <= 1:
        return upper_deadline_word(deadlines)
    positives = [i for i, s in enumerate(offsets) if s > 0]
    if len(positives) == 1:
        return one_long_word(deadlines)
    width = max(map(abs, offsets))
    if n < 6*width:
        raise ValueError("this frame requires a sufficiently long calendar")
    k = frame_scale(offsets)
    if k:
        high = [i for i, s in enumerate(offsets) if s >= 2*k][:3*k]
        suffix, late = high[:k], high[k:]
    else:
        k = 1
        final = max(positives, key=offsets.__getitem__)
        other = next(i for i in positives if i != final)
        remaining = [i for i, s in enumerate(offsets) if s >= 0 and i not in (final, other)]
        if not remaining:
            raise ValueError("the one-retirement frame requires another nonnegative job")
        suffix, late = [final], [remaining[0], other]
    reserved = set(suffix+late)
    fixed = [i for i, s in enumerate(offsets) if i not in reserved and s >= -k][:width-k]
    if len(fixed) != width-k:
        raise ValueError("too few fixed guard columns")
    reserved.update(fixed)
    retired = [i for i in range(n) if i not in reserved][:k]
    reserved.update(retired)
    stride = max(1, k//2)
    slopes = [(min(s, 2*k+1)+k)//stride for s in offsets]
    core = sorted((i for i in range(n) if i not in reserved), key=slopes.__getitem__, reverse=True)
    rows = [[None]*len(core) for _ in range(3)]
    for j in range(stride):
        tasks = core[j::stride]
        ranks = packet_rows([slopes[i] for i in tasks])
        for row, order in zip(rows, ranks):
            row[j::stride] = [tasks[i] for i in order]
    for row in rows:
        row.extend(fixed)
        row.extend(suffix)
    a, b, c = rows
    early = [i for i in retired for _ in range(3)]
    return early + a[:-k] + late + a[-k:] + b + late + c + late


if __name__ == "__main__":
    rng = Random(981)
    count = 0
    for w in (2, 3, 6, 9, 12, 16, 24, 32, 60, 101):
        n = 700*w+(w % 2)
        fast = (n-w)//2
        families = [[-w]*fast+[w]*(n-fast), [-w, 1, w]+[0]*(n-3)]
        pattern = list(range(-w, w+1))
        mixed = pattern*(n//(2*len(pattern)))
        families.append(mixed+[w]*(n-len(mixed)))
        for s in families:
            rng.shuffle(s)
            ds = [n+x for x in s]
            verify_schedule(3, ds, construct(ds))
            count += 1
    for w in (514, 518):
        n = 200*w
        offsets = [-w]*8 + [1]*5000 + [2]
        offsets += [0]*(n-len(offsets))
        rng.shuffle(offsets)
        ds = [n+x for x in offsets]
        assert frame_scale(offsets) == 0 and round_debt(w-1) > w-1
        verify_schedule(3, ds, construct(ds))
        count += 1
    assert all(q <= round_debt(q) and 128*(round_debt(q)-q) <= q for q in range(1, 50000))
    # An unscaled lane with a large negative slope that is genuinely rounded.
    slopes = [-513]*8+[7]*5000
    rows = packet_rows(slopes)
    for row in rows:
        assert sorted(row) == list(range(len(slopes)))
    positions = [{i: j for j, i in enumerate(row)} for row in rows]
    for i, slope in enumerate(slopes):
        assert all(right[i]-left[i] <= slope for left, right in zip(positions, positions[1:]))
    print(f"Verified {count} complete words, the geometric grid, and a lane requiring rounding.")
