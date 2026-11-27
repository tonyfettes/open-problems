"""Scale-free word certificates for six to nine jobs beside D-3 common jobs."""

from fractions import Fraction
from itertools import combinations_with_replacement
from random import Random
from subprocess import run

from check_exceptional_words import calendar, cycle_weights, edges, linear


CASES = {
    6: (
        'Int',
        [(1, 1, 0), (1, 2, 0), (1, 3, 0), (1, 4, 0), (1, 5, 0), (1, 6, 1), (2, 1, 1), (2, 2, 1), (2, 3, 1), (2, 4, 1), (2, 5, 1), (2, 6, 2), (3, 1, 1), (3, 1, 2), (3, 2, 1), (3, 2, 2), (3, 3, 1), (3, 3, 2), (3, 4, 1), (3, 4, 2), (3, 5, 2)],
        [
            "ABABABCDEFCDEFCDEF",
            "AABACDBEFBCDCEDFEF",
            "ADBCEABCFADBCEFDEF",
            "AAABDCEBFCDBECFDEF",
            "FABCDEABCFDEABCDEF",
            "BCDEFABCDEFABCDEAF",
            "CDEFABCDEFABCDEAFB",
            "DEFABCDEFABCDEFABC",
            "AACBADCBEFBCDEFDEF",
            "EAFBCDAEFBCDAEFBCD",
        ],
    ),
    7: (
        'Real',
        [(3, 2, 1), (3, 3, 2), (3, 5, 2)],
        [
            "AAABCDEFGBCDEBFCGDEFG",
            "AAABCDEBCFGDBECDEFGFG",
            "ABAACBDEFBGCDEFCDEGFG",
            "BCDAEBAFGBCADEFGCDEFG",
        ],
    ),
    8: (
        'Int',
        [(1, 1, 0), (1, 2, 0), (1, 3, 0), (1, 4, 0), (1, 5, 0), (1, 6, 0), (1, 7, 0), (1, 8, 1), (2, 1, 1), (2, 2, 1), (2, 3, 1), (2, 4, 1), (2, 5, 1), (2, 8, 2), (3, 1, 1), (3, 1, 2), (3, 2, 1), (3, 2, 2), (3, 3, 1), (3, 3, 2), (3, 4, 2), (3, 5, 2), (3, 6, 2), (3, 7, 2)],
        [
            "ABCABACBDEFGHCDEFGHDEFGH",
            "ABCDAABCDEFGHBCDEFGHEFGH",
            "AAABDCEFGBHCDBEFCGDHEFGH",
            "BCDAEFGAHBCDAEFGHBCDEFGH",
            "ADECFBAGHDEBCAFGBHDECFGH",
            "ACEDBAFGHCBAEDFBGHCDEFGH",
        ],
    ),
    9: (
        'Int',
        [(1, 1, 0), (1, 2, 0), (1, 4, 0), (1, 5, 0), (1, 7, 0), (1, 8, 0), (2, 1, 1), (2, 2, 1), (2, 3, 1), (2, 4, 1), (2, 7, 1), (2, 9, 2), (3, 1, 1), (3, 1, 2), (3, 2, 1), (3, 2, 2), (3, 3, 2), (3, 4, 2), (3, 5, 2), (3, 6, 2), (3, 7, 2), (3, 8, 2)],
        [
            "AAABCDEFGHIBCDEFGHBICDEFGHI",
            "ABCDEFAGHBCIDEFAGHBCDEFIGHI",
            "BCDAEFGHIBCDAEFGHIBCADEFGHI",
        ],
    ),
}


def verify(k, sort, normals, words):
    names = "abcdefghi"[:k]
    bounds = [
        "(>= H 16)", "(>= a 1)", "(<= " + " ".join(names) + ")",
        f"(<= {names[-1]} (+ (* 3 H) {3*k - 12}))",
    ]
    for head, count, tail in normals:
        u = (head,) * count + (tail,) * (k - count)
        lhs = linear((-sum(u)**2, *(3*x*x for x in u), 0))
        products = " ".join(f"(* {w} {label})" for w, label in zip(u, names))
        bounds.append(f"(or (>= {lhs} 1) (and (= {lhs} 0) (= {products})))")
    for word in words:
        cycles = sorted(cycle_weights(3, edges(3, word, k)))
        terms = " ".join(f"(<= {linear(cycle)} -1)" for cycle in cycles)
        bounds.append(f"(or {terms})")
    logic = "QF_LIA" if sort == "Int" else "QF_LRA"
    query = [f"(set-logic {logic})"]
    query.extend(f"(declare-const {v} {sort})" for v in "H" + names)
    query.extend(f"(assert {clause})" for clause in bounds)
    query.append("(check-sat)")
    answer = run(["z3", "-in"], input="\n".join(query), capture_output=True,
                 text=True, check=True)
    assert answer.stdout.strip() == "unsat", (k, answer.stdout, answer.stderr)


def replay(k, words):
    # Start from actual density-one or near-boundary data, then verify every visit.
    rng = Random(k)
    count = 0
    for d in (16, 17, 24, 45, 71):
        cap = 3*d + 3*k - 12
        for _ in range(160):
            raw = sorted(rng.randint(d//2, cap) for _ in range(k-1))
            budget = 3 - sum(Fraction(d, e) for e in raw)
            if budget <= 0:
                continue
            last = max(raw[-1], -(-d // budget))
            if last <= cap:
                calendar(d, 3, (*raw, last), words)
                count += 1
        # All exceptions equal at the density boundary, including k=9.
        value = (k*d + 2)//3
        calendar(d, 3, (value,)*k, words)
        count += 1
    return count


if __name__ == "__main__":
    for k, (sort, normals, words) in CASES.items():
        verify(k, sort, normals, words)
        print(f"{k} further tasks: certified {len(words)} words; replayed {replay(k, words)} profiles.")
