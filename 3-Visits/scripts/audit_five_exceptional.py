"""Independent Fourier–Motzkin check of the five-exception word catalogue.

Input data shared with the cycle checker: the words and Cauchy–Schwarz vectors.
All calendar inequalities and their projection are rebuilt here. Requires z3
on PATH. Run with python3 -B audit_five_exceptional.py.
"""

from collections import Counter
from itertools import chain, product
from subprocess import run

from five_exceptional_catalogue import FIVE


PARAMETERS = ("H", "A", "B", "C", "D", "E")


def projected_margins(word, r):
    """Return affine expressions which must all be nonnegative for the word.

    An expression has coordinates for the free columns, the six integer
    parameters H,A,...,E, and a constant. Keeping the smallest constant for
    identical linear parts keeps precisely the strongest inequality.
    """
    labels = "ABCDEF" if "F" in word else "ABCDE"
    if Counter(word) != {label: 3 for label in labels}:
        raise ValueError(f"Invalid multiplicities in {word}")
    width = r + int("F" in word)
    size = width + len(PARAMETERS) + 1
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
        period = common if label == "F" else expression([(width + PARAMETERS.index(label), 1)])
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

    # On H >= r+1 and 1 <= A <= ... <= E, compare margins in the
    # nonnegative coordinates H-(r+1), A-1, B-A, ..., E-D. A margin
    # dominating another in every coordinate is redundant.
    def coefficients(v):
        slopes = tuple(sum(v[j:6]) for j in range(1, 6))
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


def smt_affine(vector):
    terms = [str(vector[-1])]
    terms.extend(f"(* {c} {p})" for c, p in zip(vector, PARAMETERS) if c)
    return "(+ " + " ".join(terms) + ")"


def audit_row(r, weights, words):
    # N = H - r + 5. These are the complementary cases of the reductions in
    # the proof: remove the longest task, handle a large second minimum, or
    # (at r=5) invoke the unique-long-deadline theorem.
    bounds = [f"(>= H {r+1})", "(<= 1 A B C D E)", f"(<= E (+ (* 3 H) {12-3*r}))"]
    if r >= 4:
        bounds.append(f"(<= B (+ H {3-r}))")
    if r == 5:
        bounds.append("(>= D (+ H 1))")

    for u in weights:
        if len(u) != 5 or any(type(x) is not int or x < 0 for x in u) or not any(u):
            raise ValueError(f"Invalid Cauchy–Schwarz vector {u}")
        margin = smt_affine((-sum(u)**2, *(r*x*x for x in u), 0))
        products = " ".join(f"(* {x} {p})" for x, p in zip(u, PARAMETERS[1:]))
        bounds.append(f"(or (>= {margin} 1) (and (= {margin} 0) (= {products})))")

    for word in words:
        failure = " ".join(f"(<= {smt_affine(v)} -1)" for v in projected_margins(word, r))
        bounds.append(f"(or {failure})")

    # A negative integral margin is at most -1. Use integers in every row.
    query = ["(set-logic QF_LIA)"]
    query.extend(f"(declare-const {p} Int)" for p in PARAMETERS)
    query.extend(f"(assert {condition})" for condition in bounds)
    query.append("(check-sat)")
    result = run(["z3", "-in"], input="\n".join(query), text=True, capture_output=True, check=True)
    if result.stdout.strip() != "unsat":
        raise AssertionError((r, result.stdout, result.stderr))
    print(f"r={r:2d}  {len(words):2d} words  QF_LIA  unsat", flush=True)


def main():
    if set(FIVE) != set(range(3, 15)):
        raise ValueError("The catalogue must cover every r from 3 through 14")
    for r, (weights, words) in sorted(FIVE.items()):
        audit_row(r, weights, words)


if __name__ == "__main__":
    main()
