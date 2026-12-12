"""Verify exceptional-task word covers and reconstruct their integer calendars."""

from itertools import combinations_with_replacement
from math import prod
from subprocess import run
from string import ascii_lowercase, ascii_uppercase

from verify_theorems import verify_schedule


# Each row contains Cauchy-Schwarz weights and words on the earliest nine slots.
THREE = {
    4: ([(1, 1, 1), (2, 1, 1), (3, 3, 2), (3, 3, 1)],
        ["AAABBCBCC", "AAABCBBCC", "AABCABCBC", "ABACBABCC", "ABCABCABC"]),
    5: ([(2, 2, 1), (3, 3, 1)], ["ABABCABCC", "AAABBCBCC", "AAABCBCBC"]),
    6: ([(1, 1, 1), (3, 3, 1)], ["ABCABCABC", "AABABBCCC", "AAABCBCBC"]),
    7: ([(3, 3, 2), (2, 1, 0)], ["AAABCBCBC", "AABABBCCC"]),
    8: ([(3, 3, 2), (2, 1, 0)], ["AABABBCCC", "AAABCBBCC"]),
}


FOUR = {
    4: (
        [(1, 1, 0, 0), (1, 1, 1, 1), (2, 2, 1, 1)],
        ['AABABBCCDCDD', 'AAABBCDBCCDD', 'AAABCBBDCCDD'],
    ),
    5: (
        [(1, 1, 0, 0), (1, 1, 1, 1), (2, 1, 1, 1), (2, 2, 1, 0), (2, 2, 1, 1), (2, 2, 2, 1), (3, 3, 2, 2), (4, 4, 4, 3)],
        ['AAABCBBCDCDD', 'AAABBCDBCCDD', 'AABABBCCDCDD', 'AAABCDBBCCDD', 'ABACDBABCDCD', 'AABCDABCDBCD', 'ABCADBCABDCD', 'ABCDABCDABCD'],
    ),
    6: (
        [(1, 1, 0, 0), (1, 1, 1, 0), (2, 2, 1, 1), (2, 2, 2, 1)],
        ['AAABCDBCDBCD', 'ABABCDABCCDD', 'AAABCBCBCDDD', 'AABABBCCDCDD', 'AABABCBCCDDD', 'AAABBCBCDCDD'],
    ),
    7: (
        [(1, 1, 0, 0), (1, 1, 1, 0), (1, 1, 1, 1), (2, 2, 1, 1), (2, 2, 2, 1)],
        ['AABABCBCCDDD', 'AABABBCDCCDD', 'AAABCDBBCDCD', 'AAABCBCDBCDD', 'AAABCDBCDBCD', 'ABCABCDABCDD'],
    ),
    8: (
        [(1, 1, 0, 0), (1, 1, 1, 0), (1, 1, 1, 1), (2, 2, 1, 1), (2, 2, 2, 1)],
        ['AABABBCDCCDD', 'AABCABBCCDDD', 'AAABCBDCBCDD', 'ABCDABCDABCD', 'AAABCDBCDBCD'],
    ),
    9: (
        [(1, 1, 0, 0), (2, 2, 1, 1), (2, 2, 2, 1)],
        ['AAABBCDBCCDD', 'AABCABBCCDDD', 'AAABCDBCDBCD', 'AABABBCCDCDD'],
    ),
    10: (
        [(1, 1, 0, 0), (1, 1, 1, 1), (2, 2, 1, 1), (2, 2, 2, 1)],
        ['AAABCDBBCDCD', 'AAABCBBCCDDD', 'AABCABBCCDDD', 'AABABBCDCCDD'],
    ),
    11: (
        [(1, 1, 0, 0), (1, 1, 1, 1), (2, 2, 1, 1), (2, 2, 2, 1)],
        ['AABABBCDCCDD', 'AABCABBCCDDD', 'AAABCDBBCCDD'],
    ),
}


def slot_position(slot, holes):
    """A date is row*D + p[column] + tail_offset, with p[0] = 0."""
    if slot >= 3 * holes:
        return 3, 0, slot - 3*holes + 1
    row, col = divmod(slot, holes)
    return row, col + 1, 0


def edges(holes, word, k):
    """An edge i -> j of weight L asserts p[j] - p[i] <= L."""
    labels = ascii_uppercase[:len(word) // 3]
    assert sorted(word) == sorted(labels * 3)
    assert len(labels) >= k
    # Coefficients of (D, exceptional deadlines in order, constant).
    graph = [(0, holes, (1,) + (0,) * (k + 1))]
    graph.extend((i, i - 1, (0,) * (k + 1) + (-1,)) for i in range(1, holes + 1))
    last = {}
    for slot, letter in enumerate(word):
        row, col, tail = slot_position(slot, holes)
        prev_row, prev_col, prev_tail = last.get(letter, (0, 0, 0))
        weight = [prev_row - row] + [0] * k + [prev_tail - tail]
        label = labels.index(letter)
        weight[1 + label if label < k else 0] += 1
        graph.append((prev_col, col, tuple(weight)))
        last[letter] = (row, col, tail)
    return graph


def cycle_weights(r, graph):
    outgoing = [[] for _ in range(r + 1)]
    for u, v, weight in graph:
        outgoing[u].append((v, weight))

    def visit(start, u, seen, total):
        for v, weight in outgoing[u]:
            value = tuple(a + b for a, b in zip(total, weight))
            if v == start:
                yield value
            elif v > start and v not in seen:
                yield from visit(start, v, seen | {v}, value)

    return {weight for start in range(r + 1)
            for weight in visit(start, start, {start}, (0,) * len(graph[0][2]))}


def linear(coeffs):
    terms = [str(coeffs[-1])]
    names = "H" + ascii_lowercase[:len(coeffs)-2]
    terms.extend(f"(* {c} {v})" for c, v in zip(coeffs[:-1], names, strict=True) if c)
    return "(+ " + " ".join(terms) + ")"


def minimal_cycle_weights(weights, minimum_d):
    """Keep the cycle margins whose negativity can witness word failure.

    Write D = minimum_d + h and the sorted deadlines as t_i = 1 + x_1
    + ... + x_i. Then h and every x_i are nonnegative. In these variables
    a margin's slopes on the x_i are suffix sums of its deadline coefficients.
    Its constant is the value at (minimum_d, 1, ..., 1). Dropping a margin
    whose coefficients and constant dominate another's preserves the union
    of negative-margin events. A nonnegative margin never contributes.
    """
    kept = []
    for weight in sorted(weights):
        slopes = tuple(sum(weight[i:-1]) for i in range(1, len(weight)-1))
        constant = weight[-1] + minimum_d * weight[0] + slopes[0]
        coeffs = (weight[0], *slopes, constant)
        if min(coeffs) >= 0:
            continue
        if any(all(x >= y for x, y in zip(coeffs, old)) for _, old in kept):
            continue
        kept = [(w, old) for w, old in kept
                if not all(x >= y for x, y in zip(old, coeffs))]
        kept.append((weight, coeffs))
    return [weight for weight, _ in kept]


def verify_coverage(k, r, case, integer=None, minimum_d=None, *, prune_cycles=False):
    normals, words = case
    if not 1 <= k <= len(ascii_lowercase):
        raise ValueError("A distinct letter is required for every exceptional task")
    names = ascii_lowercase[:k]
    constraints = [
        f"(>= H {max(r + 1, minimum_d or 0)})", "(>= a 1)", "(<= " + " ".join(names) + ")",
        f"(<= {names[-1]} (+ (* 3 H) {3*(k-r-1)}))",
    ]
    if r >= k - 1:
        constraints.append(f"(<= b (+ H {k-r-2}))")
    if r == k:
        constraints.append(f"(>= {names[-2]} (+ H 1))")  # Otherwise at most one deadline exceeds N.
    for u in normals:
        coeffs = (-sum(u)**2, *(r * i * i for i in u), 0)
        lhs = linear(coeffs)
        equal_products = " ".join(f"(* {i} {v})" for i, v in zip(u, names))
        constraints.append(f"(or (>= {lhs} 1) (and (= {lhs} 0) (= {equal_products})))")

    for word in words:
        holes = r + len(word)//3 - k
        weights = sorted(cycle_weights(holes, edges(holes, word, k)))
        if prune_cycles:
            weights = minimal_cycle_weights(weights, max(r + 1, minimum_d or 0))
        if not weights:
            # No negative cycle is possible for this word anywhere in the row.
            constraints.append("false")
            continue
        impossible = " ".join(f"(<= {linear(w)} -1)" for w in weights)
        constraints.append(f"(or {impossible})")

    # Two four-exception certificates use integrality beyond the rounded cuts.
    if integer is None:
        integer = k == 4 and r in (6, 9)
    statements = ["(set-logic QF_LIA)" if integer else "(set-logic QF_LRA)"]
    sort = "Int" if integer else "Real"
    statements.extend(f"(declare-const {v} {sort})" for v in "H" + names)
    statements.extend(f"(assert {c})" for c in constraints)
    statements.append("(check-sat)")
    result = run(["z3", "-in"], input="\n".join(statements), text=True,
                 capture_output=True, check=True)
    if result.stdout.strip() != "unsat":
        raise AssertionError((r, result.stdout, result.stderr))


def calendar(d, r, periods, words=None):
    """Recover integer columns for a word by shortest path potentials."""
    values = (d, *periods, 1)
    k = len(periods)
    if words is None:
        words = (THREE if k == 3 else FOUR)[r][1]
    for word in words:
        mobile = len(word)//3 - k
        free = r + mobile
        if free > d:
            continue
        graph = [(u, v, sum(x*y for x, y in zip(w, values)))
                 for u, v, w in edges(free, word, k)]
        p = [0] * (free + 1)
        for _ in range(free + 1):
            changed = False
            for u, v, bound in graph:
                if p[v] > p[u] + bound:
                    p[v] = p[u] + bound
                    changed = True
            if not changed:
                break
        else:
            continue
        holes = [x - p[0] for x in p[1:]]
        short = [x for x in range(1, d + 1) if x not in holes]
        events = [(j*d + column, label) for label, column in enumerate(short) for j in range(3)]
        for slot, letter in enumerate(word):
            row, col, tail = slot_position(slot, free)
            day = row*d + (holes[col-1] if col else 0) + tail
            index = ascii_uppercase.index(letter)
            label = d-r+index if index < k else len(short)+index-k
            events.append((day, label))
        dates = [day for day, _ in events]
        assert len(dates) == len(set(dates))
        deadlines = [d] * (d-r) + list(periods)
        last = [0] * len(deadlines)
        output = []
        for day, label in sorted(events):
            assert 1 <= day - last[label] <= deadlines[label]
            last[label] = day
            output.append(label)
        verify_schedule(3, deadlines, output)
        return output
    raise AssertionError((d, r, periods))


def check(k, cases, maximum_d):
    profiles = 0
    for r, case in cases.items():
        verify_coverage(k, r, case)
        for d in range(r + 1, maximum_d + 1):
            n = d - r + k
            for prefix in combinations_with_replacement(range(1, 3*n - 2), k - 1):
                if prefix[1] >= n - 1 or (k == r == 4 and prefix[2] <= d):
                    continue
                den = prod(prefix)
                room = r*den - d*sum(den // x for x in prefix)
                if room <= 0:
                    continue
                last = max(prefix[-1], (d*den + room - 1) // room)
                if last <= 3*n - 3:
                    calendar(d, r, (*prefix, last))
                    profiles += 1
    print(f"{k} exceptions: proved {len(cases)} unbounded cases and replayed {profiles} calendars.")


if __name__ == "__main__":
    check(3, THREE, 40)
    check(4, FOUR, 16)
