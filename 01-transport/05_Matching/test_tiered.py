"""Independent small checks for the strongly polynomial construction."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from random import Random
import sys
from tiered import block_plan, repair, solve, bound, layouts, parameters, anchors, cell


def exact_plan(c, a, h, price):
    """Direct enumerate free column choices for each entire row, then releases."""
    L = len(price)
    best = sum(price[0] for _ in c)
    for owner in product(*[[-1] + [j for j, y in enumerate(c) if y >= x] for x in a]):
        used = [j for j in owner if j >= 0]
        if len(used) != len(set(used)):
            continue
        for rel in product(range(L+1), repeat=len(c)):
            fee = sum(price[k] for k in rel if k < L)
            if fee >= best or any(j >= 0 and h[i] >= rel[j] for i, j in enumerate(owner)):
                continue
            v = list(c)
            for i, j in enumerate(owner):
                if j >= 0:
                    v[j] -= a[i]
            ok = True
            for i in sorted(range(len(a)), key=lambda i: h[i]):
                if owner[i] >= 0:
                    continue
                todo = a[i]
                for j in reversed(range(len(v))):
                    if rel[j] <= h[i]:
                        take = min(todo, v[j])
                        v[j] -= take
                        todo -= take
                if todo:
                    ok = False
                    break
            if ok:
                best = fee
    return best


def exact_value(a, b, f):
    """An optimal forest exists by cycle cancellation. Remove any leaf."""
    @lru_cache(None)
    def rec(a, b):
        if not any(a):
            return 0
        return min(f[i] + rec(a[:i]+(max(0, x-y),)+a[i+1:],
                              b[:j]+(max(0, y-x),)+b[j+1:])
                   for i, x in enumerate(a) if x
                   for j, y in enumerate(b) if y)
    return rec(tuple(a), tuple(b))


def all_compositions(s, n):
    for comb in combinations(range(1, s), n-1):
        yield tuple(y - x for x, y in zip((0,)+comb, comb+(s,)))


def check_repairs(quick):
    info = Counter()
    L = 3
    for m in range(1, 4):
        for v in combinations_with_replacement(range(4 if quick else 7), m):
            for rel in product(range(L+1), repeat=m):
                w = [sum(x for x, k in zip(v, rel) if k > t) for t in range(L)]
                for mask in product((0, 1), repeat=L):
                    rhs = [q - (q//m)*z for q, z in zip(w, mask)]
                    if sorted(rhs, reverse=True) != rhs:
                        continue
                    moved = repair(v, rel, rhs)
                    info["profiles"] += 1
                    active = 0
                    for t in range(L):
                        needed = sum(v)-rhs[t]
                        assert sum(x for x, r in zip(v, moved) if r <= t) >= needed
                        active += sum(r <= t < k for r, k in zip(moved, rel))
                    info["active prefix advances"] += active
                    info["max separate advances"] = max(
                        info["max separate advances"], sum(j != k for j, k in zip(rel, moved)))
    # A later row of size 8 is reserved in a column of size 14.
    # Before repair, a size-1 row needs a whole extra activation.
    assert repair((6, 5), (2, 2), (10, 10)) == (0, 2)
    assert repair((10, 9, 8), (1, 2, 3), (21, 13, 6)) == (0, 1, 2)
    print("repairs", dict(info), flush=True)


def block_checks(quick):
    rng = Random(20261227)
    stats = Counter()
    def check(c, a, h, price):
        expected = exact_plan(c, a, h, price)
        paid, updated, match, original = block_plan(c, a, h, price, stats)
        assert paid <= expected
        assert all(j < 0 or (original[j] > t and c[j] >= x)
                   for x, j, t in zip(a, match, h))
        v = list(c)
        for i, j in enumerate(match):
            if j >= 0:
                v[j] -= a[i]
        for t in range(len(price)):
            assert sum(y for y, k in zip(v, updated) if k <= t) >= sum(
                x for x, l, j in zip(a, h, match) if l <= t and j < 0)
            assert sum(j <= t < k for j, k in zip(updated, original)) <= 1
        stats["paid below exact opening price"] += (paid < expected)
    samples = [x for n in range(1, 4) for x in combinations_with_replacement(range(1, 4), n)]
    for c, a in product(samples, repeat=2):
        if sum(a) > sum(c):
            continue
        for L in range(1, len(a)+1):
            h = rng.sample(range(L), L)+[rng.randrange(L) for _ in range(len(a)-L)]
            rng.shuffle(h)
            check(c, a, h, tuple(4**(L-i-1) for i in range(L)))
    for _ in range(40 if quick else 250):
        q = rng.choice([1009, 2**120, 2**300-1])
        c = tuple(q+rng.randrange(16) for _ in range(3))
        a = (q+rng.randrange(9), q+rng.randrange(6), q-18)
        check(c, a, (0, 1, 2), (12, 5, 1))
    assert stats["advances"] and stats["unequal_merges"]
    print("block oracle", dict(stats), flush=True)


def global_checks(quick):
    rng = Random(261227)
    totals = Counter()
    worst = F(1)

    def check_case(a, b, f, params):
        nonlocal worst
        rho, k = params
        gamma = rho / (k*(rho-1))
        power = F(1) if 2*gamma >= 1 else 1 - 1 / (2*rho-gamma)
        opt = exact_value(a, b, f)
        x, flow = solve(a, b, f, *params)
        assert min(map(min, flow)) >= 0 and tuple(map(sum, flow)) == tuple(a)
        assert tuple(map(sum, zip(*flow))) == tuple(b)
        assert x == sum(price for row, price in zip(flow, f) for z in row if z)
        assert opt <= x <= bound(*params)*opt - power*max(f)
        if opt:
            worst = max(worst, F(x, opt))
        else:
            totals["zero"] += 1
        totals["cases"] += 1
        totals["optimal"] += x == opt

    param_list = ((F(3, 2), 24), (F(2), 3), (F(5, 3), 1), parameters("1/7"))
    for n, m in product(range(1, 4), repeat=2):
        for total in range(max(n, m), 5 if quick else 7):
            for a, b in product(all_compositions(total, n), all_compositions(total, m)):
                for price in sorted({(0,)*n, (3,)*n, (0, 6, 2)[:n], (2, 12, 1)[:n], (9, 1, 8)[:n]}):
                    check_case(tuple(F(x, 7) for x in a), tuple(F(x, 7) for x in b),
                               tuple(F(x, 11) for x in price), param_list[0])

    for _ in range(15 if quick else 120):
        n, m = rng.randint(2, 4), rng.randint(2, 4)
        total = rng.randint(max(m, n), 14)
        a = rng.choice(list(all_compositions(total, n)))
        b = rng.choice(list(all_compositions(total, m)))
        f = [F(rng.randint(0, 45), rng.choice((1, 101, 2**160, 3))) for _ in a]
        check_case(a, b, f, rng.choice(param_list))

    # Endpoint comparisons, gaps, ties, fractions and huge fee ranges.
    for _ in range(30 if quick else 600):
        f = [F(rng.choice((0, 1, 2, 3, 2**2048, 2**2048-1)), rng.randint(1, 7))
             for _ in range(rng.randint(1, 17))]
        rho = rng.choice([F(2), F(5, 4), F(3, 2)])
        k = rng.randint(1, 9)
        actual = list(layouts(f, rho, k))
        if not any(f):
            assert not actual
            continue
        oracle = []
        todo = sorted([i for i in range(len(f)) if f[i]], key=lambda i: (-f[i], i))
        by_tier = []
        while todo:
            p = f[todo[0]]
            tier = [(len(by_tier), i, p) for i in todo if f[i] >= p/rho]
            todo = todo[len(tier):]
            by_tier.append(tier)
        for prefix in [k, *range(1, k)]:
            groups = [by_tier[:prefix]] + [by_tier[i:i+k] for i in range(prefix, len(by_tier), k)]
            oracle.append(tuple(tuple(s for group in block for s in group) for block in groups))
        assert actual == list(dict.fromkeys(oracle))
        for idx, tier in enumerate(by_tier):
            total = sum(block[0][2] for parts in oracle for block in parts if block[0][0] > idx)
            assert total*(rho-1) <= tier[0][2]
            totals["tier sums"] += 1
    print("full solver", dict(totals), "observed maximum", worst, flush=True)


def constants(quick):
    for q in (F(3, 17), F(2**3859, 99), F(1, 2**1023)):
        grid = anchors([q, 1, q/1000], [3*q], 0, 2)
        assert cell(0, 0, grid, 6) == (0, 0)
        assert cell(q, 2*q, grid, 6)[1] == -3
        assert cell(2*q-q/100, 2*q, grid, 6)[1] == -1
        assert cell(2*q, 2*q-q/100, grid, 6)[1] == 0
    for n in range(1, 70):
        for d in range(1, 94):
            eps = F(n, d)
            assert bound(*parameters(eps)) < F(3, 2)+eps
    assert bound() == F(40, 23) and bound(*parameters("1/10")) == F(2499, 1562)
    assert bound(*parameters("1/100")) == F(1136352, 752551)
    for n in ([2, 4, 6] if quick else [2, 3, 4, 6, 8, 16, 32]):
        cost, flow = solve([n+1]*n, [n]*n + [1]*n, [1]*n)
        assert cost == 3*n-1
        print("family, n, cost, optimum", n, cost, 2*n)
    print("PASS, including 6417 precision parameters.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python -O.")
    quick = "--quick" in sys.argv
    check_repairs(quick)
    block_checks(quick)
    global_checks(quick)
    constants(quick)
