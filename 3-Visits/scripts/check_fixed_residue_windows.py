"""Check the C - 1 fixed-column obstruction with exact real linear arithmetic."""

import subprocess

from verify_theorems import verify_schedule


def window_formula(exception_bound):
    lines = ["(set-logic QF_LRA)"]
    for name in "pqxyz":
        lines.append(f"(declare-const {name} Real)")
    lines.extend([
        "(assert (and (< 0 p) (< p q) (<= q 16)))",
        "(assert (and (< 0 x) (< x y) (< y z) (<= z 54)))",
        f"(assert (and (<= x {exception_bound}) (<= (- y x) {exception_bound}) "
        f"(<= (- z y) {exception_bound})))",
    ])
    phases = [(a, offset) for a in "pq" for offset in (0, 16, 32)]
    phases.extend((a, 0) for a in "xyz")

    def shifted(a, offset):
        if offset == 0:
            return a
        if offset < 0:
            return f"(- {a} {-offset})"
        return f"(+ {a} {offset})"

    dates = [shifted(a, offset) for a, offset in phases]
    lines.append("(assert (distinct " + " ".join(dates) + "))")
    count = [f"(ite (and (< u {t}) (<= {t} (+ u 18))) 1.0 0.0)" for t in dates]
    lines.append("(define-fun count ((u Real)) Real (+ " + " ".join(count) + "))")

    cuts = {"0.0", "18.0"}
    for a, offset in phases:
        for shift in (0, 18, 36):
            cuts.add(shifted(a, offset - shift))
    cuts = sorted(cuts)
    for j, t in enumerate(cuts):
        lines.extend([
            f"(define-fun inside{j} () Bool (and (<= 0 {t}) (<= {t} 18)))",
            f"(define-fun first{j} () Real (count {t}))",
            f"(define-fun second{j} () Real (count (+ 18 {t})))",
            f"(assert (=> inside{j} (<= (+ (count 0) (* 2 first{j})) 9)))",
        ])
    for i, u in enumerate(cuts):
        for j, v in enumerate(cuts):
            lines.append(f"(assert (=> (and inside{i} inside{j} (<= {u} {v})) "
                         f"(<= (+ (count 0) first{j} second{i}) 9)))")
    lines.append("(check-sat)")
    return "\n".join(lines)


def check_repairs(g):
    d = 18 * g
    named = {g: "A", 3*g: "A", 19*g: "A", 5*g: "B", 21*g: "B", 37*g: "B",
             23*g: "X", 39*g: "X", 41*g: "X"}
    other_cols = [c for c in range(1, d + 1) if c not in (g, 3*g, 5*g)]
    long_label = {c: i + 3 for i, c in enumerate(other_cols)}
    word = []
    for t in range(1, 3*d + 1):
        if t in named:
            word.append("ABX".index(named[t]))
        else:
            word.append(long_label[(t - 1) % d + 1])
    verify_schedule(3, [16*g, 16*g, 24*g] + [d] * (d - 3), word)

    phase_sets = [[4*g+1, 6*g+1], [2*g+1, 4*g+1, 6*g+1], [1, 2*g+1, 6*g+2, 6*g+3]]
    def count(j, row):
        return sum(c > j for c in phase_sets[row]) + sum(c <= j for c in phase_sets[row+1])
    assert max(count(j, 0) for j in range(d + 1)) == 3
    assert max(count(j, 1) for j in range(d + 1)) == 4


def check():
    for bound, expected in ((24, "unsat"), (25, "sat")):
        result = subprocess.run(["z3", "-in"], input=window_formula(bound), text=True,
                                capture_output=True, check=True)
        assert result.stdout.strip() == expected, result.stdout
    for g in range(1, 101):
        check_repairs(g)
    print("Verified both normalized real models and 100 scale factors for each repair.")


if __name__ == "__main__":
    check()
