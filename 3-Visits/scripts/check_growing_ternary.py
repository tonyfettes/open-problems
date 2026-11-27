"""Three visits in growing bands around g and 3g, using reserved last visits."""
from math import lcm
from random import Random

from verify_theorems import verify_schedule


def construct(g, w, short, long):
    m, ell = len(short), len(long)
    if not (1 <= w < g and m >= 4*w and ell >= 50*w):
        raise ValueError("outside the growing-band theorem")
    return _schedule(g, w, short, long)


def construct_by_expanded_deadlines(g, w, short, long):
    """Use the expanded-deadline bound, including instances with few long tasks."""
    m = len(short)
    if not (1 <= w < g and g >= 5*w*w and 6*w <= m <= g-w):
        raise ValueError("outside the expanded-deadline theorem")
    return _schedule(g, w, short, long)


def _schedule(g, w, short, long):
    m, ell = len(short), len(long)
    if any(abs(d-g) > w for d in short) or any(abs(e-3*g) > w for e in long):
        raise ValueError("deadline outside its band")
    ds = list(short) + list(long)
    common = lcm(*set(ds))
    if sum(common // d for d in ds) > common:
        raise ValueError("density exceeds one")
    if not ell:
        return list(range(m)) * 3

    tail = sorted(range(m, m+ell), key=ds.__getitem__)
    excess = max(3*m + j - ds[task] for j, task in enumerate(tail, 1))
    if excess <= 0:
        return list(range(m)) * 3 + tail * 3

    period = (3*m + ell + 2) // 3
    eligible = [i for i, d in enumerate(short) if d >= period]
    assert len(eligible) >= excess
    chosen = set(eligible[:excess])
    dated = {}
    for i, task in enumerate(eligible[:excess], period-excess+1):
        for repeat in range(3):
            dated[i + repeat*period] = task
    ordinary = [i for i in range(m) if i not in chosen] * 3 + tail * 3
    # Compact unused days after the ordinary calendar has ended.
    word = []
    cursor = 0
    for day in range(1, max(dated) + 1):
        if day in dated:
            word.append(dated[day])
        elif cursor < len(ordinary):
            word.append(ordinary[cursor])
            cursor += 1
    return word + ordinary[cursor:]


if __name__ == '__main__':
    tests = delayed = 0
    rng = Random(137)
    for w in (1, 2, 3, 5, 8):
        g = 100*w*w + 21
        m = g // 2
        for f in range(-w-1, 2*w+1):
            ell = 3*(g-m)+f
            for tilt in (0, w):
                short = [g+w] * m
                long = [3*g-w+tilt] * ell
                # Give both bands interior types while retaining a dense lower tail.
                for i in range(0, m, 7):
                    short[i] = rng.randint(g-w, g+w)
                for i in range(0, ell, 11):
                    long[i] = rng.randint(3*g-w, 3*g+w)
                common = lcm(*set(short + long))
                if sum(common//d for d in short + long) > common:
                    continue
                rng.shuffle(short)
                rng.shuffle(long)
                verify_schedule(3, short + long, construct(g, w, short, long))
                delayed += any(3*m+j > e for j,e in enumerate(sorted(long),1))
                tests += 1
    assert delayed > 0
    print(f"Verified {tests} growing-band schedules, including {delayed} with delayed visits.")

    for w in (1, 2, 7, 20, 40):
        g, m = 45*w, 20*w
        ell = 75*w + w//2
        short, long = [g+w]*m, [3*g-w]*ell
        assert 3*m + ell > long[-1] and ell < 120*w*w
        verify_schedule(3, short + long, construct(g, w, short, long))
    print("Verified 5 schedules of linear width, all with delayed visits.")

    expanded = delayed = 0
    verify_schedule(3, [25]*6, construct_by_expanded_deadlines(25, 1, [25]*6, []))
    for w in (1, 2, 3, 5, 8):
        g = 5*w*w + 20
        for m in (6*w, (6*w+g-w)//2, g-w):
            for f in range(-w-1, 2*w+1):
                ell = 3*(g-m) + f
                # A family below the original quadratic long-count bound.
                assert 0 < ell < 120*w*w
                short = [g+w] * m
                long = [3*g-w] * ell
                for j in range(0, m, 6):
                    short[j] = rng.randint(g-w, g+w)
                for j in range(0, ell, 4):
                    long[j] = rng.randint(3*g-w, 3*g+w)
                common = lcm(*set(short + long))
                if sum(common//d for d in short + long) > common:
                    continue
                rng.shuffle(short)
                rng.shuffle(long)
                word = construct_by_expanded_deadlines(g, w, short, long)
                verify_schedule(3, short + long, word)
                delayed += any(3*m+j > e for j, e in enumerate(sorted(long), 1))
                expanded += 1
    assert delayed > 0
    print(f"Verified {expanded} expanded-deadline schedules, including {delayed} with delayed visits.")
