#!/usr/bin/env python3
"""Exact rational checks of the analytic 9/10 reduction constants."""
from fractions import Fraction as F
from math import factorial


def exp_bounds(x, degree=16):
    assert 0 <= x <= 1 and degree >= 1
    lower = sum((x**j / factorial(j) for j in range(degree + 1)), F(0))
    first = x ** (degree + 1) / factorial(degree + 1)
    upper = lower + first / (1 - x / (degree + 2))
    return lower, upper


def main():
    c = F(9, 10)
    p = 1 / (3 * c)
    # Integrate Phi in three regions: y=1, 1/3<=y<=p, 0<=y<=1/3.
    # The second breakpoint t1 has t1/a=r^(-p/(1-p)) because 3*p*c=1.
    A = 5/(6*p) - F(1,2) + 1/(3*(1-2*p))
    assert A == F(85,28) and 3*p*c == 1
    B = 3 * p * p * c*c / (1 - 2*p)
    assert B == F(9, 7)
    # g(r)=(85/28)*r^(-10/17) - B/r is decreasing for r>=1.
    assert F(85, 28)*F(10,17) > B
    r = F(21, 5)
    assert (F(85, 28)/(1+B/r))**17 < r**10
    print('span: n < 21*a/5')
    elo, ehi = exp_bounds(F(1,10))
    assert F(23,21) < elo <= ehi < F(21,19)
    # Max_j>=2 (2j-1)*exp(-(j-2)/10) is at j=11.
    e9lo, e9hi = exp_bounds(F(9,10))
    e1lo, e1hi = exp_bounds(F(1))
    assert 21 / e1hi > 1  # j=1 never exceeds the upper bound for j>=2
    upper = 9*(ehi-1) + 210*(1/e9lo - 1/e1hi)/152
    assert upper < 1
    print('pair-rounding cutoff a >= 152: upper bound', float(upper))
    # Integer bin endpoints improve average reciprocal cost by eta/d^2.
    eta = F(11,25)
    assert (1-1/elo-F(1,149))/(2*F(1,10)) > eta
    Llo=10*(elo-1)
    Bhi=210*(1/e9lo-1/e1hi)
    Dhi=Bhi-(Llo-1)-eta/3
    assert Dhi>0
    upper149=9*(ehi-1)+Dhi/149+eta/149**2
    assert upper149<1
    print('minimum-task cutoff a >= 149: upper bound',float(upper149))
    N = (21*148-1)//5
    print('finite range: 6 <= a <= 148, n <=', N, ', d_max <=',3*N-3)

if __name__ == '__main__':
    main()
