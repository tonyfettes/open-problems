"""Independent Fourier–Motzkin check of the exceptional-word catalogues.

Input data shared with the cycle checker: the words and Cauchy–Schwarz vectors.
All calendar inequalities and their projection are rebuilt here. Requires z3
on PATH. Select an exceptional count or the four-column large-width rows.
"""

import argparse
from collections import Counter, defaultdict
from itertools import chain, product
from operator import sub
from string import ascii_uppercase
from subprocess import run

from five_exceptional_catalogue import FIVE


def prune_redundant_sums(inequalities, width):
    """Discard consequences of adding a parameter-only bound to another bound.

    Two parallel bounds have identical remaining column coefficients. If the
    affine expression for one is at least their sum w+c, then w >= 0 and the
    parameter-only c >= 0 imply it. Compare the linear parts exactly and
    allow the constant to be larger than that sum.

    The sum of the exceptional deadline coefficients is nonnegative: each
    original gap adds one deadline, and elimination only adds inequalities.
    Use only closed summands c of positive such weight. An open remainder w
    then has strictly smaller weight, even if the weight of c equals that of
    the discarded bound. For a closed discarded bound also insist that c
    has strictly smaller weight. Thus induction on weight justifies every
    deletion simultaneously, including a remainder that is itself deleted.
    """
    groups = defaultdict(dict)
    for row in inequalities:
        columns = row[:width]
        linear = row[width:-1]
        groups[columns][linear] = row[-1]
    no_columns = (0,) * width
    closed = groups.get(no_columns, {})

    # The first parameter is the common deadline; the others are exceptions.
    def weight(linear):
        return sum(linear[1:])

    summands = sorted((weight(linear), linear, constant)
                      for linear, constant in closed.items() if weight(linear) > 0)
    if not summands:
        return inequalities
    retained = []

    def implied(linear, constant, candidates, max_weight, parallel):
        for cost, vector, offset in candidates:
            if cost > max_weight:
                break
            remainder = tuple(map(sub, linear, vector))
            bound = parallel.get(remainder)
            if bound is not None and constant >= bound + offset:
                return True
        return False

    discarded = set()
    for cost, linear, constant in summands:
        if implied(linear, constant, retained, cost - 1, closed):
            discarded.add(linear)
        else:
            retained.append((cost, linear, constant))

    result = set()
    for columns, parallel in groups.items():
        for linear, constant in parallel.items():
            if columns == no_columns:
                if linear in discarded:
                    continue
            elif implied(linear, constant, retained, weight(linear), parallel):
                continue
            result.add((*columns, *linear, constant))
    return result


def projected_margins(word, r, parameters):
    """Return affine expressions which must all be nonnegative for the word.

    An expression has coordinates for the free columns, the integer
    parameters (common deadline first), and a constant. For identical linear
    parts the smallest constant gives the strongest inequality.
    """
    k = len(parameters) - 1
    labels = ascii_uppercase[:len(word) // 3]
    if len(labels) < k or Counter(word) != {label: 3 for label in labels}:
        raise ValueError(f"Invalid multiplicities in {word}")
    width = r + len(labels) - k
    size = width + len(parameters) + 1
    zero = (0,) * size

    def expression(terms):
        coeffs = [0] * size
        for index, coefficient in terms:
            coeffs[index] += coefficient
        return tuple(coeffs)

    def combine(left, right, sign=1):
        return tuple(x + sign*y for x, y in zip(left, right))

    inequalities = set()
    columns = [expression([(i, 1)]) for i in range(width)]
    for before, after in zip([zero] + columns, columns):
        # Strict order is a gap of at least one on the integer calendar.
        inequalities.add(combine(combine(after, before, -1), expression([(-1, -1)])))
    common = expression([(width, 1)])
    inequalities.add(combine(common, columns[-1], -1))

    dates = [combine(column, expression([(width, row)]))
             for row in range(3) for column in columns]
    dates.extend(expression([(width, 3), (-1, offset)])
                 for offset in range(1, len(word) - 3*width + 1))
    previous = {label: zero for label in labels}
    for label, date in zip(word, dates):
        index = ord(label) - ord("A")
        period = expression([(width + 1 + index, 1)]) if index < k else common
        inequalities.add(combine(combine(period, previous[label]), date, -1))
        previous[label] = date

    # Eliminate each column by pairing every upper bound with every lower
    # bound. Each surviving variable keeps coefficient +/-1 when present,
    # since the original constraints only bound differences of two columns.
    # At integral parameters, reconstruction chooses an integer in each
    # resulting interval: both endpoints are integral.
    remaining = set(range(width))
    while remaining:
        def pair_count(col):
            return (sum(x[col] > 0 for x in inequalities)
                    * sum(x[col] < 0 for x in inequalities))

        col = min(remaining, key=lambda i: (pair_count(i), i))
        remaining.remove(col)
        if any(abs(x[col]) > 1 for x in inequalities):
            raise AssertionError("non-unit column coefficient")
        lower = [x for x in inequalities if x[col] > 0]
        upper = [x for x in inequalities if x[col] < 0]
        retained = (x for x in inequalities if x[col] == 0)
        combined = (combine(lo, hi) for lo, hi in product(lower, upper))
        next_bounds = {}
        for bound in chain(retained, combined):
            linear, const = bound[:-1], bound[-1]
            next_bounds[linear] = min(const, next_bounds.get(linear, const))
        inequalities = {(*linear, const) for linear, const in next_bounds.items()}
        inequalities = prune_redundant_sums(inequalities, width)

    # On H >= r+1 and 1 <= A <= B <= ..., compare margins in the
    # nonnegative coordinates H-(r+1), A-1, B-A, and subsequent differences. A margin
    # dominating another in every coordinate is redundant.
    def coefficients(v):
        slopes = tuple(sum(v[j:-1]) for j in range(1, len(parameters)))
        baseline = v[-1] + (r+1)*v[0] + slopes[0]
        return (v[0], *slopes, baseline)

    minimal = []
    for v in sorted({x[width:] for x in inequalities}):
        coords = coefficients(v)
        if all(a >= 0 for a in coords):
            continue
        if any(all(a >= b for a, b in zip(coords, other)) for _, other in minimal):
            continue
        minimal = [(w, other) for w, other in minimal
                   if not all(a >= b for a, b in zip(other, coords))]
        minimal.append((v, coords))
    return [v for v, _ in minimal]


def smt_affine(vector, parameters):
    terms = [str(vector[-1])]
    terms.extend(f"(* {c} {p})" for c, p in zip(vector, parameters) if c)
    return "(+ " + " ".join(terms) + ")"


def audit_row(r, weights, words, k=5, minimum_d=None):
    names = tuple(f"e{i}" for i in range(1, k + 1))
    parameters = ("H", *names)
    # Delete an appendable last task, then apply the second-minimum and
    # unique-long-deadline theorems in their respective parameter ranges.
    minimum_d = max(r + 1, minimum_d or 0)
    bounds = [f"(>= H {minimum_d})", f"(<= 1 {' '.join(names)})",
              f"(<= {names[-1]} (+ (* 3 H) {3*(k-r-1)}))"]
    if r >= k - 1:
        bounds.append(f"(<= {names[1]} (+ H {k-r-2}))")
    if r == k:
        bounds.append(f"(>= {names[-2]} (+ H 1))")

    for u in weights:
        if len(u) != k or any(type(x) is not int or x < 0 for x in u) or not any(u):
            raise ValueError(f"Invalid Cauchy–Schwarz vector {u}")
        margin = smt_affine((-sum(u)**2, *(r*x*x for x in u), 0), parameters)
        products = " ".join(f"(* {x} {p})" for x, p in zip(u, names))
        bounds.append(f"(or (>= {margin} 1) (and (= {margin} 0) (= {products})))")

    for word in words:
        margins = projected_margins(word, r, parameters)
        failure = " ".join(f"(<= {smt_affine(v, parameters)} -1)" for v in margins)
        bounds.append(f"(or {failure})")

    # A negative integral margin is at most -1. Use integers in every row.
    query = ["(set-logic QF_LIA)"]
    query.extend(f"(declare-const {p} Int)" for p in parameters)
    query.extend(f"(assert {condition})" for condition in bounds)
    query.append("(check-sat)")
    result = run(["z3", "-in"], input="\n".join(query), text=True, capture_output=True, check=True)
    if result.stdout.strip() != "unsat":
        raise AssertionError((r, result.stdout, result.stderr))
    print(f"r={r:2d}  k={k:2d}  D >= {minimum_d}  {len(words):2d} words  QF_LIA  unsat", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int, choices=(5, 6), nargs="?")
    parser.add_argument("--four-columns", action="store_true",
                        help="check the six large-width rows at deficiency four")
    args = parser.parse_args()
    if args.four_columns:
        if args.count is not None:
            parser.error("choose either the exceptional count or --four-columns")
        from check_deficiency_four_large_k import ROWS
        if set(ROWS) != set(range(7, 13)):
            raise ValueError("missing or extra four-column rows")
        for k, (minimum_d, weights, words) in sorted(ROWS.items()):
            if minimum_d > 97:
                raise ValueError(f"uncovered width 97 for k={k}")
            audit_row(4, weights, words, k, minimum_d)
        return
    count = args.count or 5
    if count == 5:
        catalogue, expected = FIVE, range(3, 15)
    else:
        from six_exceptional_catalogue import SIX
        catalogue, expected = SIX, range(4, 18)
    if set(catalogue) != set(expected):
        raise ValueError(f"Missing or extra rows for {count} exceptions")
    for r, (weights, words) in sorted(catalogue.items()):
        audit_row(r, weights, words, count)


if __name__ == "__main__":
    main()
