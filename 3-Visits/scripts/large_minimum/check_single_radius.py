"""Scalar tests only. No enumeration of calendar layouts or proof of coverage."""
from fractions import Fraction as Q
from math import ceil
from itertools import product

c = Q(1, 50)


def check_fill(n, C, J, K, v, eta, lam):
    F = 10**9 * (K+1)**4 / (eta**2 * lam)
    Z = 1 / (4 * F * (J+1))
    L0 = max(n+2, C/v, 2*F*(J+1)*(C+2), F*(J+1)**3)
    r = min(Z/2, 1/(4*L0))
    L = ceil(L0)
    assert 0 < r < Z and 2*r*L0 < 1 and L < 1/r
    assert Q(C,L) <= v
    for N in [L, L+1, 7*L+3]:
        W = ceil(N*Z) + C + 1
        assert (J+1)*W <= N/F and N >= F*(J+1)**3
    return F,Z,L0


def run():
    counts = [0]*4
    for n,C in product([0,1,2,3,4,7,10,30,100],[5000,10000,10**9]):
        J = 1000*(n+ceil(2*(n+3)/c)+10)**2
        K = C+2*J+10
        for s in [Q(1,10), Q(1,7), Q(1,10**20), Q(249,1000)]:
            v = s*c*c/(32*(n+1)*(J+1))
            assert 2*v < s/(4*(J+1)) and 2*n*v/c**2 < s/4
            F,Z,L0 = check_fill(n,C,J,K,v,s/4,s/4)
            A = 64*10**9*(K+1)**4
            assert F == A/s**3
            for r in [Q(0),Z/2,Z,1/(2*L0),1/L0]:
                assert (r<Z) == (4*A*(J+1)*r<s**3)
                assert (2*r*L0<1) == (2*r*(n+2)<1 and 2*r*C<v and
                    4*r*A*(J+1)*(C+2)<s**3 and 2*r*A*(J+1)**3<s**3)
            counts[0]+=1
        Z = Q(1,1000)
        L0 = max(n+2,(n+200*(2*C+6))/(1-400*Z))
        r = min(Z/2,1/(4*L0))
        L = 1/(2*r)
        assert L-n >= 200*(2*Z*L+2*C+6)
        assert ceil(L)<=1/r and C/L == 2*C*r
        counts[1]+=1
        if n < 2:
            continue
        if n%2 == 0:
            q=C+2*n+15
            a=Q(1,10**11*q*q)
            L=max(n+2,10**12*q**4,4*C/a)
            assert a/2+C/L <= 3*a/4 < a
            counts[2]+=1
        for k in range(n+1,2*n+1):
            center=Q(n,k)
            lam=Q(1,10000*(k+1))
            v=min(lam/8,(1-center)/4,c*c/(100*(n+1)))
            check_fill(n,C,J,K,v,Q(1,10),lam)
            assert center+2*v<1 and 2*v<lam
            for x in (center-2*v,center+2*v):
                assert abs(n*(1/x-1)-(k-n))<=2*n*v/c**2<Q(1,10)
            counts[3]+=1
    print('Scalar parameter sets by type:',counts)


if __name__=='__main__':
    run()
