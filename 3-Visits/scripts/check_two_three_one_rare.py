"""Exact periods 2g, 3g, and one task with arbitrary deadline e."""
from check_two_exceptional_tasks import construct as two_exceptions
from check_upper_deadline import two_period_word
from verify_theorems import verify_schedule


def lift(g, a, b, width, text):
    """Keep the seed columns, then add one column per pair A or triple B."""
    small_a = sorted({letter for letter in text if letter.islower()})
    small_b = sorted({letter for letter in text if letter.isupper() and letter != "X"})
    labels = dict(zip(small_a, range(len(small_a))))
    labels.update(zip(small_b, range(a, a+len(small_b))))
    labels["X"] = a+b
    assert (a-len(small_a))%2 == 0 and (b-len(small_b))%3 == 0
    lanes = [[i, i+1]*3 for i in range(len(small_a), a, 2)]
    lanes += [[i, i+1, i+2]*3 for i in range(a+len(small_b), a+b, 3)]
    assert len(lanes)+width == g
    result = []
    for row in range(max(9, (len(text)+width-1)//width)):
        result.extend(labels[ch] for ch in text[row*width:(row+1)*width])
        result.extend(lane[row] for lane in lanes if row < len(lane))
    return result


def construct(g, a, b, e):
    if g <= 0 or min(a,b) < 0 or e <= 0:
        raise ValueError("invalid deadline or multiplicity")
    deficit = 6*g-3*a-2*b
    if e*deficit < 6*g:
        raise ValueError("density exceeds one")
    period = [2*g]*a+[3*g]*b
    if not a or not b:
        return two_period_word(period+[e])
    if deficit >= 9:
        return [a+b]*3 + two_period_word([2*g-3]*a+[3*g-3]*b)
    if deficit == 1:
        return lift(g,a,b,1,"aaBaXBBXX")
    if deficit in (2,3):
        return two_period_word(period+[3*g if deficit == 2 else 2*g])
    if deficit == 4:
        if b == 1:
            ids = sorted((a,a+1), key=(period+[e]).__getitem__)
            first, second = [(period+[e])[i] for i in ids]
            remap = ids+list(range(a))
            return [remap[i] for i in two_exceptions(2*g,a,first,second)]
        return lift(g,a,b,3,"XXXabABCDabABaCbDABCD")
    if deficit == 5:
        return lift(g,a,b,2,"XXXaABaAaBAB")
    if deficit == 6:
        return lift(g,a,b,1,"XXX")
    if deficit == 7:
        if a >= 3:
            return lift(g,a,b,3,"XXXabcAabcabAcA")
        if b >= 4:
            return lift(g,a,b,3,"XXXaABCDaABaCDABCD")
        return [a+b,a+b,0,a+b,a,0,0,a,a]
    return lift(g,a,b,3,"XXXabABabaAbBAB")


if __name__ == "__main__":
    small = larger = 0
    for g in range(1, 23):
        for a in range(2*g+1):
            for b in range(3*g+1):
                delta = 6*g-3*a-2*b
                if delta <= 0:
                    continue
                e = (6*g+delta-1)//delta
                verify_schedule(3, [2*g]*a+[3*g]*b+[e], construct(g,a,b,e))
                small += 1
    for g in (41, 62, 101):
        for delta in range(1, 10):
            for a in range(1,2*g):
                rem = 6*g-delta-3*a
                if rem < 2 or rem % 2:
                    continue
                b = rem//2
                e = (6*g+delta-1)//delta
                verify_schedule(3, [2*g]*a+[3*g]*b+[e], construct(g,a,b,e))
                larger += 1
    print(f"Verified {small:,} small instances and {larger:,} larger boundary words.")
