"""Conservative integer recurrence for irreducible cores with rho < 37/42.
Requires the pinwheel bounds 5/6, 17/20 (minimum >=4), and 1-3/sqrt(a).
"""
Q = 10**12
B = 42*Q


def ceiling_for_next(i, lower):
    S = 37*Q-42*lower

    def covers(D):
        a = D-2*i
        if a < 2:
            return False
        b = S*D
        den = B*a
        if 6*b < 5*den:
            return True
        if a >= 4 and 20*b < 17*den:
            return True
        return b < den and (den-b)**2 > 9*B*B*a

    lo = 2*i+1
    hi = lo+1
    while not covers(hi):
        hi *= 2
    while lo+1 < hi:
        mid = (lo+hi)//2
        if covers(mid):
            hi = mid
        else:
            lo = mid
    return hi-1


def cutoff(a):
    assert a >= 2
    lower = Q//a
    for i in range(1, 10000):
        if 42*lower >= 37*Q:
            return i-1, lower
        lower += Q//ceiling_for_next(i, lower)
    raise RuntimeError('No cutoff established within the loop limit')


if __name__ == '__main__':
    for a in (2,3,4,5,6,7,8,9,10,15,20,50,100,635):
        m, lower = cutoff(a)
        print(f'a<={a}: m<={m}; next lower numerator={lower}/{Q}')
