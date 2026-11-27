"""Check the common-price theorem against the original finite LP dual in Z3."""

from itertools import combinations
from math import lcm
from subprocess import run


def check(shortest, largest):
    horizon = 3 * shortest

    def price(t):
        return f"p{t}" if t <= horizon else "0"

    commands = ["(set-logic QF_LRA)"]
    for t in range(1, horizon + 1):
        commands += [f"(declare-const {price(t)} Real)", f"(assert (>= {price(t)} 0))"]
    total = " ".join(price(t) for t in range(1, horizon + 1))
    commands.append(f"(assert (= (+ {total}) 1))")
    for d in range(shortest, largest + 1):
        commands.append(f"(declare-const use{d} Bool)")
        for a in range(1, d + 1):
            for b in range(a, a + d + 1):
                for c in range(b, b + d + 1):
                    cost = f"(+ {price(a)} {price(b)} {price(c)})"
                    commands.append(f"(assert (=> use{d} (>= (* {d} {cost}) 1)))")

    queries = []
    for size in range(largest - shortest + 1):
        for others in combinations(range(shortest + 1, largest + 1), size):
            ds = (shortest,) + others
            queries.append(ds)
            enabled = " ".join(f"use{d}" for d in ds)
            commands.append(f"(check-sat-assuming ({enabled}))")
    output = run(["z3", "-in"], input="\n".join(commands), text=True, capture_output=True,
                 check=True).stdout.splitlines()
    if len(queries) != len(output):
        raise ValueError(output)
    for ds, answer in zip(queries, output):
        expected = "sat" if lcm(*ds) <= 3 * shortest else "unsat"
        if answer != expected:
            raise ValueError((ds, answer, expected))
    return len(queries)


if __name__ == "__main__":
    count = sum(check(a, 9) for a in range(1, 10))
    print(f"Checked the common-price criterion for {count} deadline sets.")
