"""Three permutations from a quadratic bound on the signed displacement budget."""

from random import Random


def packet_rows(real_offsets, virtual_offsets):
    if real_offsets.keys() & virtual_offsets.keys():
        raise ValueError("real and virtual labels must be disjoint")
    offset = real_offsets | virtual_offsets
    positive, negative = {}, {}
    tail = []
    for period, group in ((1, real_offsets), (2, virtual_offsets)):
        # Pop from the end in decreasing order of absolute offset.
        positive[period] = sorted((t for t in group if group[t] > 0), key=group.__getitem__)
        negative[period] = sorted((t for t in group if group[t] < 0),
                                  key=group.__getitem__, reverse=True)
        tail.extend(t for t in group if group[t] == 0)

    rows = [[], [], []]
    for np, needs in negative.items():
        for dp, donors in positive.items():
            if not needs or not donors:
                continue
            both_real = np == dp == 1
            if both_real:
                s = -offset[needs[-1]]
                if len(donors) < 2 * s:
                    tail.extend(donors)
                    donors.clear()
                    continue
                previous = [donors.pop() for _ in range(s)]
                rows[0].extend(previous)
                rows[1].extend(previous)
            while needs and donors:
                s = -offset[needs[-1]]
                width = 2 * s if (dp, np) == (2, 1) else s
                if len(donors) < width:
                    tail.extend(donors)
                    donors.clear()
                    break
                d = [donors.pop() for _ in range(width)]
                v = offset[d[-1]]
                height = 2 * v if (dp, np) == (1, 2) else v
                n = [needs.pop() for _ in range(min(len(needs), height))]
                if both_real:
                    blocks = (d + n, n + d, n + previous)
                    previous = d
                elif (dp, np) == (1, 2):
                    blocks = (d + n, n[:v] + d + n[v:], n + d)
                elif (dp, np) == (2, 1):
                    blocks = (d + n, d[:s] + n + d[s:], n + d)
                else:
                    blocks = (d + n, d + n, n + d)
                for row, block in zip(rows, blocks):
                    row.extend(block)
            if both_real:
                rows[2].extend(previous)
        if needs:
            raise ValueError("insufficient signed budget for the displacement sweep")
    for donors in positive.values():
        tail.extend(donors)
    for row in rows:
        row.extend(tail)
    return tuple(rows)


def verify(real, virtual):
    rows = packet_rows(real, virtual)
    labels = real.keys() | virtual.keys()
    for row in rows:
        assert len(row) == len(labels) and set(row) == labels
    a, b, c = ({x: j for j, x in enumerate(row)} for row in rows)
    assert all(max(b[x] - a[x], c[x] - b[x]) <= s for x, s in real.items())
    assert all(c[x] - a[x] <= s for x, s in virtual.items())


def check():
    rng = Random(112122)
    cases = 0
    for w in range(1, 19):
        for _ in range(35):
            real, virtual = {}, {}
            n = rng.randrange(2, 30 * w)
            for label in range(n):
                (real if rng.randrange(2) else virtual)[label] = rng.randint(-w, w)
            net = 2 * sum(real.values()) + sum(virtual.values())
            while net < 80 * w * w:
                group, weight = (real, 2) if rng.randrange(2) else (virtual, 1)
                s = min(rng.randint(1, w), max(1, (80 * w * w - net) // weight))
                group[n] = s
                net += weight * s
                n += 1
            verify(real, virtual)
            cases += 1
    print("Verified three-permutation cores:", cases)


if __name__ == "__main__":
    check()
