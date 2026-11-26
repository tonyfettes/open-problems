"""Expand the six cubic certificates in multiplicity_three.md with SymPy."""
from sympy import Poly, symbols


def certificate(v, u, w, total, cap, variables):
    sizes = (u, w-u, total-w)
    denominators = [6*y-z for y, z in zip((cap, w+v, total+u), sizes)]
    p, q, r = denominators
    polynomial = 6*(sizes[0]*q*r + sizes[1]*p*r + sizes[2]*p*q) - p*q*r
    poly = Poly(polynomial, *variables)
    coefficients = [poly.coeff_monomial((i, j, k, 3-i-j-k))
                    for i in range(4) for j in range(4-i) for k in range(4-i-j)]
    assert poly.is_homogeneous and poly.total_degree() == 3
    assert min(coefficients) >= 0 and poly.coeff_monomial(variables[2]**3) == 72
    return min(coefficients), sum(1 for c in coefficients if c > 0)


def check():
    x, y, b, z = variables = symbols("x y b z")
    v = x
    u = v+b
    w = u+z
    result = [certificate(v, u, w, w+2*v+y, w+v, variables)]
    for j in range(5):
        if j < 4:
            offset, gap = x+z, (j+1)*x+j*z
        else:
            offset, gap = x, 4*x+z
        v = offset+y
        u = v+b
        w = u+gap
        total = w+2*y
        result.append(certificate(v, u, w, total, total-v, variables))
    assert result == [(0, 16), (72, 20), (72, 20), (72, 20), (72, 20), (24, 20)]
    print("Six cubic certificates verified:", result)


if __name__ == "__main__":
    check()
