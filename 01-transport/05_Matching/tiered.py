"""Deterministic PFCT-S algorithm. See TieredTransport.pdf and 分层算法.md.

Positive, exactly balanced marginals. The only charge is fee[i] for each
positive entry in row i. Amounts are divisible. Only the standard library
is needed. Use integers, Fraction or decimal / rational strings.

This is the proof implementation. For practical use see plan.py. The degree
in the number of rows and columns grows with the requested accuracy.
"""
from fractions import Fraction as Q
from itertools import groupby
from bisect import bisect_right
from math import ceil

DEFAULT = Q(3, 2), 24


def bound(rho=DEFAULT[0], width=DEFAULT[1]):
    """A priori multiplier. The greedy solution is always included."""
    rho = Q(rho)
    if not (rho > 1 and type(width) is int and width >= 1):
        raise ValueError("Expected rho > 1 and a positive integer width")
    gamma = rho / (width * (rho - 1))
    return ((4*rho - 1) / (2*rho - gamma) if 2*gamma < 1 else Q(2))


def parameters(epsilon):
    """For fixed epsilon > 0 yield a strict (3/2 + epsilon) guarantee."""
    eps = Q(epsilon)
    if eps <= 0:
        raise ValueError("epsilon must be positive")
    x = min(eps, Q(1, 3))
    width = ceil((1+x)*(3+2*x) / (2*x*x*(1+2*x)))
    pair = (1 + x, width)
    assert bound(*pair) < Q(3, 2) + eps
    return pair


def layouts(f, rho, width):
    """Group rows in descending price order. No logarithms or empty tiers."""
    ids = sorted((i for i, y in enumerate(f) if y), key=lambda i: (-f[i], i))
    if not ids:
        return
    levels = []
    tier = -1
    for i in ids:
        if not levels or f[i]*rho < levels[-1][2]:
            tier += 1
            price = f[i]
        levels.append((tier, i, price))
    # Later offsets duplicate the first layout if all levels fit in one block.
    for offset in range(min(width, levels[-1][0] + 1)):
        yield tuple(tuple(group) for _, group in
                    groupby(levels, key=lambda z: (z[0] - offset) // width))


def anchors(gaps, a, base, m):
    """Finite strong arithmetic grid for partial totals, including zero.

    Every positive W or T lies in [v,2*v) for a grid point v>0.
    """
    seed = {base, *gaps, *a}
    limit = m * (len(gaps) + 1)
    grid = {0}
    power = 1
    while power <= limit:
        grid.update(power*y for y in seed if y > 0)
        power *= 2
    return sorted(grid)


def cell(w, t, grid, scale):
    """Only the bin number and the scale index enter the key. Keep true sums."""
    upper = max(w, t)
    if not upper:
        return (0, 0)
    index = bisect_right(grid, upper)-1
    v = grid[index]
    assert 0 < v <= upper < 2*v
    # Python // here is exact floor, including for negative differences.
    return index, ((w-t)*scale)//v


def residuals(c, a, match):
    v = list(c)
    for i, j in enumerate(match):
        if j >= 0:
            v[j] -= a[i]
    return tuple(v)


def targets(c, a, h, match, length):
    unused = sum(c) - sum(a)
    return tuple(unused + sum(a[i] for i, j in enumerate(match)
                              if j < 0 and h[i] > t) for t in range(length))


def unopened(v, rel, length):
    return tuple(sum(x for x, k in zip(v, rel) if k > t) for t in range(length))


def repair(v, rel, target):
    """Advance releases of residuals only. Always reserve the matched rows.

    On every prefix at most one activation is additional to the given plan.
    The latter may have W_t > T_t, but must satisfy M (W_t - T_t) <= W_t.
    """
    now = list(rel)
    length = len(target)
    m = len(v)
    for t in range(length):
        closed = [j for j in range(m) if now[j] > t]
        debt = sum(v[j] for j in closed) - target[t]
        if debt > 0:
            j = max(closed, key=lambda z: (v[z], -z))
            assert v[j] >= debt
            now[j] = t
        assert sum(k <= t for k in now) <= sum(k <= t for k in rel) + 1
    assert all(x <= y for x, y in zip(unopened(v, now, length), target))
    return tuple(now)


def block_plan(c, a, h, prices, stats=None):
    """Use a size sweep to choose matches and release tiers.

    Return the unrepaired charge, advanced release tiers, matches and
    original release tiers, in that order. Prices must decrease strictly.
    h contains one tier per row, starting with 0 for the most expensive.
    """
    m, n, length = len(c), len(a), len(prices)
    assert m and n and min(c) > 0 and min(a) > 0 and sum(c) >= sum(a)
    assert len(h) == n and set(h) == set(range(length))
    assert prices[-1] > 0 and all(x > y for x, y in zip(prices, prices[1:]))
    events = sorted([(-x, 0, j) for j, x in enumerate(c)] +
                    [(-x, 1, i) for i, x in enumerate(a)])
    scale = m*len(events)
    z = (0,)*length
    base = (sum(c) - sum(a),)*length
    gaps = [(events[i+1][0] if i+1 < len(events) else 0)-v
            for i, (v, _, _) in enumerate(events)]
    grid = anchors(gaps, a, base[0], m)
    # Slots by release, the two exact sums, path and payment.
    start = (z + (0,), z, base, (-1,)*m, (-1,)*n, Q(0))
    live = {(): start}
    future = [sum(a[i] for i in range(n) if h[i] > t) for t in range(length)]
    for delta, (_, side, idx) in zip(gaps, events):
        if side == 1:
            for t in range(h[idx]):
                future[t] -= a[idx]
        after = {}
        for available, w, budget, releases, match, payment in live.values():
            actions = (range(length+1) if side == 0 else
                       [-1] + [k for k in range(h[idx]+1, length+1) if available[k]])
            for k in actions:
                slots = list(available)
                r1, m1, q = releases, match, payment
                inc = z
                if side == 0:
                    slots[k] += 1
                    r1 = releases[:idx] + (k,) + releases[idx+1:]
                    if k < length:
                        q += prices[k]
                elif k < 0:
                    inc = (a[idx],)*h[idx] + (0,)*(length-h[idx])
                else:
                    j = next(j for j, s in enumerate(releases) if s == k and j not in match)
                    m1 = match[:idx] + (j,) + match[idx+1:]
                    slots[k] -= 1
                counts = [0]*length
                acc = 0
                for t in reversed(range(length)):
                    acc += slots[t+1]
                    counts[t] = acc*delta
                u = tuple(x+y for x, y in zip(w, counts))
                b1 = tuple(x+y for x, y in zip(budget, inc))
                # Necessary for the final M(W-T) <= W even if every remaining
                # row is skipped. This also preserves the comparator's image.
                if any((m-1)*x > m*(y+f) for x, y, f in zip(u, b1, future)):
                    continue
                slots = tuple(slots)
                key = (slots, tuple(cell(x, y, grid, scale) for x, y in zip(u, b1)))
                old = after.get(key)
                if old is not None:
                    if stats is not None and (old[1] != u or old[2] != b1):
                        stats["unequal_merges"] = stats.get("unequal_merges", 0) + 1
                    if old[-1] <= q:
                        continue
                after[key] = (slots, u, b1, r1, m1, q)
        assert after
        live = after
        if stats is not None:
            stats["peak"] = max(stats.get("peak", 0), len(live))
            stats["states"] = stats.get("states", 0) + len(live)
    _, w, budget, releases, match, payment = min(live.values(), key=lambda s: s[-1])
    v = residuals(c, a, match)
    assert min(v) >= 0 and w == unopened(v, releases, length)
    assert budget == targets(c, a, h, match, length)
    fixed = repair(v, releases, budget)
    if stats is not None:
        stats["blocks"] = stats.get("blocks", 0) + 1
        stats["advances"] = stats.get("advances", 0) + sum(x != y for x, y in zip(releases, fixed))
    return payment, fixed, match, releases


def fill(a, rem, rows, cols, x):
    """Single moving column pointer, with zero residuals skipped."""
    k = 0
    for i in rows:
        left = a[i]
        while left:
            while k < len(cols) and not rem[cols[k]]:
                k += 1
            if k == len(cols):
                raise ArithmeticError("Released capacity exhausted")
            j = cols[k]
            take = min(left, rem[j])
            x[i][j] += take
            rem[j] -= take
            left -= take


def cost(f, x):
    return sum(y*sum(z > 0 for z in row) for row, y in zip(x, f))


def apply_block(a, f, rem, ids, h, prices, x, stats=None):
    cols = tuple(j for j, y in enumerate(rem) if y)
    lengths = tuple(rem[j] for j in cols)
    supply = tuple(a[i] for i in ids)
    payment, rel, match, before = block_plan(lengths, supply, h, prices, stats)
    for i, j in zip(ids, match):
        if j >= 0:
            x[i][cols[j]] = a[i]
            rem[cols[j]] -= a[i]
    order = sorted(range(len(cols)), key=lambda j: (rel[j], -lengths[j], j))
    shared = [cols[j] for j in order if rel[j] < len(prices)]
    fill(a, rem, [i for i, j in zip(ids, match) if j < 0], shared, x)
    extras = [sum(z > 0 for z in x[i])-1 for i in ids]
    for t in range(len(prices)):
        assert sum(v for v, y in zip(extras, h) if y <= t) <= sum(k <= t for k in before)
    assert all(not x[i][cols[j]] or match[k] == j or rel[j] <= h[k]
               for k, i in enumerate(ids) for j in range(len(cols)))
    assert sum(f[i]*v for i, v in zip(ids, extras)) <= payment
    return payment


def solve(supply, demand, fee, rho=DEFAULT[0], width=DEFAULT[1], stats=None):
    """Return total cost and matrix as exact rational numbers in input order."""
    rho = Q(rho)
    bound(rho, width)
    a, b, f = (tuple(map(Q, row)) for row in (supply, demand, fee))
    n, m = len(a), len(b)
    if not (n and m and len(f) == n and min(a) > 0 and min(b) > 0 and
            min(f) >= 0 and sum(a) == sum(b)):
        raise ValueError("Positive balanced marginals and nonnegative fees required")
    rows = sorted(range(n), key=lambda i: (-f[i], i))
    cols = sorted(range(m), key=lambda j: (-b[j], j))
    free = [i for i in rows if not f[i]]
    best = [[Q(0)]*m for _ in a]
    fill(a, list(b), rows, cols, best)
    value = cost(f, best)
    for layout in layouts(f, rho, width):
        rem = list(b)
        x = [[Q(0)]*m for _ in a]
        done = 0
        for block in layout:
            ids = tuple(i for _, i, _ in block)
            prices = tuple(dict.fromkeys(p for _, _, p in block))
            h = tuple(t - block[0][0] for t, _, _ in block)
            apply_block(a, f, rem, ids, h, prices, x, stats)
            done += len(ids)
            assert sum(0 < y < z for y, z in zip(rem, b)) <= done
        fill(a, rem, free, cols, x)
        assert not any(rem) and tuple(map(sum, x)) == a and tuple(map(sum, zip(*x))) == b
        candidate = cost(f, x)
        if candidate < value:
            value, best = candidate, x
    return value, best


if __name__ == "__main__":
    for params in (DEFAULT, parameters("1/10"), parameters("1/100")):
        print("rho, width, factor:", *params, bound(*params))
    print("example:", solve([3, 2], [1, 2, 2], [7, 1]))
