"""Fixed-size mixed-column allocation for wide_horizon.md, Section 7.1.

Labels may be ordinary or virtual; all date restrictions are paid by global
stationary ordinary reserves before this allocator is called.
"""


def allocate_regions(items, sizes, shifts, cap):
    """Return groups of exact sizes, with feasible shifted insertion budgets.

    Process nonincreasing shifts (1,1,0,0 in Section 7.1).  A group either
    has all shifted allowances >= 0 or sum >= 2*cap*Q, where Q is a common
    bound on negative shifted allowances.  The deliberately generous
    budget includes a swap overshoot for each nonempty region.
    """
    assert len(sizes) == len(shifts) and sum(sizes) == len(items)
    assert all(n >= 0 for n in sizes)
    assert all(a >= b >= 0 for a, b in zip(shifts, shifts[1:]))
    if not items:
        return [[] for _ in sizes]
    assert all(a <= cap for _, a in items)
    low = min(a for _, a in items)
    max_shift = max(shifts, default=0)
    Q = max(1, max_shift - low)
    t = 2 * cap * Q
    overshoot = cap - low
    need = sum(n*s+t+overshoot for n,s in zip(sizes,shifts) if n)
    assert sum(a for _, a in items) >= need, 'mixed allocation budget'
    remaining = list(items)
    groups = []
    for j, (n, shift) in enumerate(zip(sizes, shifts)):
        if not n:
            groups.append([])
            continue
        ordered = sorted(remaining, key=lambda it: it[1])
        inside, outside = ordered[:n], ordered[n:]
        target = n*shift+t
        cur = sum(a for _, a in inside)
        # An expensive minimum subset is harmless: every outside value is
        # then at least shift, so ALL later groups can be stationary.
        if inside[0][1] >= shift or cur >= target:
            groups.append(inside)
            assert all(a >= shift for _, a in outside)
            p = 0
            for m in sizes[j+1:]:
                groups.append(outside[p:p+m]); p += m
            assert p == len(outside)
            return groups
        i, k = 0, len(outside)-1
        while i < n and inside[i][1] < shift and cur < target:
            assert k >= 0 and outside[k][1] > inside[i][1], 'no feasible largest subset'
            cur += outside[k][1] - inside[i][1]
            inside[i], outside[k] = outside[k], inside[i]
            i += 1; k -= 1
        assert cur >= target or all(a >= shift for _,a in inside)
        assert cur <= target+overshoot
        groups.append(inside)
        remaining = outside
    assert not remaining
    return groups


def split_columns(ord_items, virt_items, sizes, shifts, g_left, g_right, cap):
    """Reserve actual ordinary columns, then allocate the rest jointly.

    sizes exclude the fixed endpoint reserves, but include virtual columns.
    """
    nonnegative = sorted((it for it in ord_items if it[1] >= 0),
                         key=lambda it: it[1])
    assert len(nonnegative) >= g_left+g_right, 'ordinary date reserve'
    chosen = nonnegative[:g_left+g_right]
    stat_l = [lid for lid, _ in chosen[:g_left]]
    stat_r = [lid for lid, _ in chosen[g_left:]]
    fixed = set(stat_l+stat_r)
    pool = [it for it in ord_items if it[0] not in fixed] + list(virt_items)
    return stat_l, stat_r, allocate_regions(pool, sizes, shifts, cap)
