"""Exact coverage proof and calendar replay for three and four exceptional tasks."""

from itertools import combinations_with_replacement
from math import prod
from subprocess import run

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


def edges(r, word):
    """An edge i -> j of weight L asserts p[j] - p[i] <= L."""
    k = len(word) // 3
    labels = "ABCD"[:k]
    assert sorted(word) == sorted(labels * 3)
    # Coefficients of (D, exceptional deadlines in order, constant).
    graph = [(0, r, (1,) + (0,) * (k + 1))]
    graph.extend((i, i - 1, (0,) * (k + 1) + (-1,)) for i in range(1, r + 1))
    last = {}
    for slot, letter in enumerate(word):
        row, col = divmod(slot, r)
        prev_row, prev_col = last.get(letter, (0, 0))
        weight = [prev_row - row] + [0] * (k + 1)
        weight[1 + labels.index(letter)] = 1
        graph.append((prev_col, col + 1, tuple(weight)))
        last[letter] = (row, col + 1)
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
    terms.extend(f"(* {c} {v})" for c, v in zip(coeffs[:-1], "Dabce") if c)
    return "(+ " + " ".join(terms) + ")"


def verify_coverage(k, r, case):
    normals, words = case
    names = "abce"[:k]
    constraints = [
        f"(>= D {r + 1})", "(>= a 1)", "(<= " + " ".join(names) + ")",
        f"(<= b (+ D {k-r-2}))", f"(<= {names[-1]} (+ (* 3 D) {3*(k-r-1)}))",
    ]
    if k == 4 and r == 4:
        constraints.append("(>= c (+ D 1))")  # Otherwise at most one deadline exceeds N.
    for u in normals:
        coeffs = (-sum(u)**2, *(r * i * i for i in u), 0)
        lhs = linear(coeffs)
        equal_products = " ".join(f"(* {i} {v})" for i, v in zip(u, names))
        constraints.append(f"(or (>= {lhs} 1) (and (= {lhs} 0) (= {equal_products})))")

    for word in words:
        weights = sorted(cycle_weights(r, edges(r, word)))
        impossible = " ".join(f"(<= {linear(w)} -1)" for w in weights)
        constraints.append(f"(or {impossible})")

    # Two four-exception certificates use integrality beyond the rounded cuts.
    integer = k == 4 and r in (6, 9)
    statements = ["(set-logic QF_LIA)" if integer else "(set-logic QF_LRA)"]
    sort = "Int" if integer else "Real"
    statements.extend(f"(declare-const {v} {sort})" for v in "D" + names)
    statements.extend(f"(assert {c})" for c in constraints)
    statements.append("(check-sat)")
    result = run(["z3", "-in"], input="\n".join(statements), text=True,
                 capture_output=True, check=True)
    if result.stdout.strip() != "unsat":
        raise AssertionError((r, result.stdout, result.stderr))


def calendar(d, r, periods):
    """Recover integer columns for a word by shortest path potentials."""
    values = (d, *periods, 1)
    for word in (THREE if len(periods) == 3 else FOUR)[r][1]:
        graph = [(u, v, sum(x*y for x, y in zip(w, values)))
                 for u, v, w in edges(r, word)]
        p = [0] * (r + 1)
        for _ in range(r + 1):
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
            row, col = divmod(slot, r)
            events.append((row*d + holes[col], len(short) + "ABCD".index(letter)))
        dates = [day for day, _ in events]
        assert len(dates) == len(set(dates))
        deadlines = [d] * len(short) + list(periods)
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
