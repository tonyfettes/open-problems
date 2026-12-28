"""Exact small checks for the folding obstruction. Python 3.10+."""
from fractions import Fraction
from functools import lru_cache


def original(m):
    deadlines = [m] * (m-1) + [2*m-1, 2*m+2]
    u = list(range(1,m-1))
    a,b = m-1,m
    word = [0,0]+u+[a,0]+u+[b,a]+u+[a,b,b]
    assert len(word) == 3*len(deadlines)
    for i,d in enumerate(deadlines):
        times = [0]+[j for j,x in enumerate(word,1) if x==i]
        assert len(times)==4
        assert all(v-u<=d for u,v in zip(times,times[1:]))
    assert sum(Fraction(1,d) for d in deadlines)==1-Fraction(m-2,m*(2*m-1)*(2*m+2))
    return deadlines


def folded(m,k):
    deadlines = original(m)
    D = deadlines[-k]
    assert all(d==m for d in deadlines[:-k])
    # Deleting idle slots preserves all upper bounds. Equal native labels
    # can be permuted together with their due dates and remaining quotas.
    @lru_cache(None)
    def dfs(day, natives, times):
        if not natives and len(times)==1+3*k:
            return True
        if natives and natives[0][0]<day:
            return False
        if len(times)<=3*k:
            for h in ([k] if len(times)>=k else []):
                if day-times[-h] > (h*D+k-1)//k:
                    return False
            if dfs(day+1,natives,times+(day,)):
                return True
        for i,(due,left) in enumerate(natives):
            if i and natives[i-1]==(due,left):
                continue
            rest = natives[:i]+natives[i+1:]
            if left>1:
                rest=tuple(sorted(rest+((day+m,left-1),)))
            if dfs(day+1,rest,times):
                return True
        return False
    return dfs(1,((m,3),)*(len(deadlines)-k),(0,))


if __name__ == '__main__':
    for m in range(2,101):
        original(m)
    print('Original words and densities checked for 2 <= m <= 100')
    for m in range(2,10):
        for k in (2,3):
            assert not folded(m,k)
        print(f'm={m}: both folds infeasible with only k-step constraints')
