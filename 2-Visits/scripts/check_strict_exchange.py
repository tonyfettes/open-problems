"""Check the two- and three-deadline results in strict_exchange.md."""
from bisect import bisect_left, bisect_right
from fractions import Fraction
from itertools import combinations

from check_flow_rounding import calendar_slack, verify_labeled_schedule
from two_visits import canonical_days


def check_insertion_lemma():
    checked = 0
    for a in range(2, 13):
        for h in range(1, a):
            eligible = set(range(h+1, a+1))
            ghosts = set(range(1, h+1))
            for g in range(1, a+4):
                # These are all length-g windows that can cover an eligible row.
                windows = [set(range(v-g+1, v+1)) for v in range(h+1, a+g)]
                for size in range(min(len(eligible), (h*a-1)//g+1)):
                    for partial in combinations(sorted(eligible), size):
                        occupied = set(partial) | ghosts
                        blocked = set(partial)
                        for window in windows:
                            if len(occupied & window) >= 2*h:
                                blocked.update(window)
                        assert eligible - blocked, (a, h, g, partial)
                        checked += 1
    return checked


def check_two_deadline_swaps():
    repairs = 0
    for n in range(2, 14):
        for a, b in combinations(range(1, 2*n+2), 2):
            for x in range(1, n):
                if x*b+(n-x)*a > a*b:
                    continue
                rows, slots = canonical_days([a]*x+[b]*(n-x))
                eligible = [p for p in rows if p <= a]
                for short in combinations(eligible, x):
                    labels = {p: a if p in short else b for p in rows}
                    before = calendar_slack(slots, labels)
                    if min(before) >= 0:
                        continue
                    s = next(u for u, slack in enumerate(before) if slack < 0)
                    for r in short:
                        if not r+a <= s < r+b:
                            continue
                        for p in eligible:
                            if labels[p] == a:
                                continue
                            candidate = labels | {r: b, p: a}
                            after = calendar_slack(slots, candidate)
                            if after[s] > before[s] and all(
                                new >= min(old, 0) for old, new in zip(before, after)
                            ):
                                repairs += 1
                                break
                        else:
                            raise AssertionError((n, a, b, x, short, r))
    return repairs


def complete_two_labels(rows, fixed, b, d, count_b, capacity):
    """Assign b or d to the unfixed rows, respecting each supplied daily bound."""
    base = {p: fixed.get(p, d) for p in rows}
    if any(p > t for p, t in base.items()):
        return None
    eligible = [p for p in rows if p not in fixed and p <= b]
    cutoffs = sorted(p+t for p, t in base.items())
    m = len(eligible)
    arcs = [(0, m, count_b), (m, 0, -count_b)]
    for i in range(m):
        arcs.extend([(i, i+1, 1), (i+1, i, 0)])
    for u, limit in enumerate(capacity):
        first = bisect_right(eligible, u-d)
        last = bisect_right(eligible, u-b)
        arcs.append((first, last, limit-bisect_right(cutoffs, u)))

    # Difference constraints F[v] <= F[u]+weight, with a common source of value zero.
    prefix = [0]*(m+1)
    for _ in range(m+1):
        changed = False
        for u, v, weight in arcs:
            if prefix[v] > prefix[u]+weight:
                prefix[v] = prefix[u]+weight
                changed = True
        if not changed:
            for i, p in enumerate(eligible):
                if prefix[i+1]-prefix[i] == 1:
                    base[p] = b
            return base
    return None


def check_three_deadline_family(k):
    g = 8*k+2
    a, b, d = 8*g, 9*g-2, 9*g
    n = d-1
    medium = b//4
    counts = (4, medium, n-4-medium)
    deadlines = [t for t, m in zip((a, b, d), counts) for _ in range(m)]
    assert sum(Fraction(m, t) for t, m in zip((a, b, d), counts)) == 1
    rows, slots = canonical_days(deadlines)
    assert rows == list(range(2, d+1))

    spikes = list(range(8, 7*g, 8))
    pairs = [(v+1, v+2) for v in spikes]
    short_rows = {2, a-2, a-1, a}
    medium_rows = {p for pair in pairs for p in pair}
    medium_rows.update(8*j+3 for j in range(1, 4*k+3))
    assert len(medium_rows) == medium and not (medium_rows & short_rows)
    labels = dict.fromkeys(rows, d)
    labels.update(dict.fromkeys(short_rows, a))
    labels.update(dict.fromkeys(medium_rows, b))
    assert sorted(labels.values()) == deadlines and all(p <= t for p, t in labels.items())

    before = calendar_slack(slots, labels)
    s = 2*a
    assert min(before) == -1
    assert [u for u, v in enumerate(before) if v < 0] == list(range(s, s+g-2))
    assert before[d] == 0 and all(before[d+v] == 0 for v in spikes)
    for p in range(g+1, 7*g+1):
        hits = bisect_left(spikes, p)-bisect_left(spikes, p-g)
        assert hits >= k
        if p % 8 in (1, 2):
            assert hits == k+1

    if k in (1, 2, 3):
        # Check every legal swap improving day s directly on the calendar.
        for r in (a-2, a-1, a):
            for p in range(2, 7*g+1):
                if labels[p] == a:
                    continue
                after = calendar_slack(slots, labels | {p: a, r: labels[p]})
                if after[s] > before[s]:
                    assert min(after[:s]) < 0

    original = labels.copy()
    donors = [v+1 for v in spikes if 5*g <= v < 6*g]
    parking = [p for p in range(2*g, 3*g+1) if p % 8 == 4]
    destinations = parking[:k-1]+[6*g]
    assert len(donors) == len(destinations) == k
    for p, t in zip(donors, destinations):
        assert labels[p] == b and labels[t] == d
        labels[p], labels[t] = labels[t], labels[p]
        after = calendar_slack(slots, labels)
        assert min(after[:s]) >= 0 and after[s] == before[s]
    assert labels[6*g] == b and labels[a] == a
    labels[6*g], labels[a] = labels[a], labels[6*g]
    assert sum(labels[p] != original[p] for p in rows) == 2*k+1
    assert sorted(labels.values()) == deadlines and min(calendar_slack(slots, labels)) >= 0
    verify_labeled_schedule(slots, labels)
    if k <= 3:
        capacity = [bisect_right(slots, u) for u in range(2*n+1)]
        assert complete_two_labels(rows, dict.fromkeys(short_rows, a), b, d, medium,
                                   capacity[:s+1]) is None
        fixed = {p: a for p in rows if labels[p] == a}
        solved = complete_two_labels(rows, fixed, b, d, medium, capacity)
        assert solved is not None and sorted(solved.values()) == deadlines
        verify_labeled_schedule(slots, solved)


if __name__ == "__main__":
    print(f"checked {check_insertion_lemma()} partially filled interval configurations")
    print(f"verified {check_two_deadline_swaps()} choices of an offending short row")
    for k in (1, 2, 3, 5, 10):
        check_three_deadline_family(k)
    print("verified density-one obstructions and their complete schedules for k = 1, 2, 3, 5, 10")
