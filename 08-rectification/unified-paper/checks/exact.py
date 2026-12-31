"""Independent arithmetic for the unified paper. Python 3, no dependencies."""
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise RuntimeError("run with assertions enabled")

cuts = [0, 3, 11, 12]
laws = {"A": (1, 1, 1), "B": (16, 1, 160)}
states = [(0, 12), (Q(3, 2), Q(45, 4)), (11, 11), (Q(23, 10), 11),
          (3, Q(15, 2)), (11, 5), (12, 0)]
rods = [(0, 1, "A", Q(760, 3)), (0, 2, "A", 24), (1, 2, "B", Q(19, 8)),
        (1, 3, "A", 380), (3, 4, "B", Q(190, 7)), (4, 5, "A", 38),
        (5, 6, "B", Q(19, 10)), (2, 6, "B", Q(17, 8))]


def primitive(row, x):
    assert 0 <= x <= cuts[-1]
    return sum(c * max(0, min(x, b)-a)
               for a, b, c in zip(cuts, cuts[1:], laws[row]))


def drops(P, R, b):
    return (Q(primitive(b, R[0])-primitive(b, P[0])),
            Q(primitive(b, P[1])-primitive(b, R[1])))


def example():
    balances = [[0, 0] for _ in states]
    reached = {0}
    for i, j, b, w in rods:
        assert i != j and i in reached and w > 0
        reached.add(j)
        curr = [w*x for x in drops(states[i], states[j], b)]
        print(f"{i}{j} {b} w={w} f={curr[0]} r={curr[1]}")
        for k, c in enumerate(curr):
            balances[i][k] += c
            balances[j][k] -= c
    assert reached == set(range(7))
    assert balances == [[644, 214]]+[[0, 0]]*5+[[-644, -214]]
    # Check all cells of the comparison path, then the two-rod equality.
    path = [(0, 12), (3, 11), (11, Q(25, 3)), (Q(111, 10), 3), (12, 0)]
    for P, R in zip(path, path[1:]):
        for i in (0, 1):
            a, b = sorted((P[i], R[i]))
            assert a < b and not any(a < c < b for c in cuts)
        assert max(x/y for x, y in (drops(P, R, b) for b in laws)) == 3
    for i, j, b, w in [(0, 2, "A", Q(3, 11)), (2, 4, "B", Q(3, 160))]:
        assert [w*z for z in drops(path[i], path[j], b)] == [3, 1]
    f, r = balances[0]
    assert Q(f, r)/3 == Q(322, 321)
    print("S=3   R=322/107   R/S=322/321")
    for x in [0, Q(1, 2), 1, 2]:
        assert (f+x > 3*(r+x)) == (x < 1)
        assert (f+x == 3*(r+x)) == (x == 1)
        print(f"shunt={x}   R/S={Q(f+x, r+x)/3}")
    dx, dy = drops(states[1], states[2], "B")
    assert dx > 0 and dy > 0 and balances[1][1]-dy != 0
    print(f"control: subtracting 1 from w12 leaves residuals {-dx}, {-dy} at 1")


def first_hits(d, B, h):
    """Count first hits by subtracting paths with any earlier first hit.

    For a fixed final level the path weights are constant, including when
    restricted to survivors. Neither an absorbing-state transition matrix
    nor a reflected image series is needed.
    """
    def count(t, x):
        if abs(x) > t or (t+x) % 2:
            return 0
        return comb(t, (t+x)//2)

    hits = []
    alive = leaves = 0
    F = E = totf = totr = Q(0)
    for t in range(d+1):
        now = []
        for x in range(-min(t, B), min(t, B)+1):
            if (t+x) % 2:
                continue
            k = (t+x)//2
            c = count(t, x)-sum(w*count(t-s, x-y) for s, y, w in hits)
            assert c >= 0
            if not c:
                continue
            if abs(x) == B:
                now.append((t, x, c))
            elif t < d:
                alive += 1
                continue
            leaves += 1
            f, r = (c*h**i/(1+h)**t for i in (k, t-k))
            totf += f
            totr += r
            if f < r:
                F += f
            else:
                E += r
        hits.extend(now)
    assert totf == totr == 1
    return F, E, alive, leaves


def odd_S(n, t, z):
    W = sum((t*t*z)**(-i)+z**(-i)/t for i in range(1, n+1))
    return (1+t*W)/(1+W)


def budgets(k, n):
    eta = Q(1, 2**k)
    d, B = 50*4**k*(k+1), 3*2**k*(k+2)
    floor = (2*n+1-eta/4-2*n*eta)/((1+eta)*(1+2*n*eta))
    count = 2*n*(3*(d+1)*(2*B+1)+6)+1
    return floor, count


def finite():
    t, h, a = Q(7, 5), Q(11, 8), Q(1, 256)
    d, B = 201, 19
    z = Q(1, 40960*22**d)
    assert z == a*(t-1)*min((t-h)/((t-1)*h), 1/(1+h))**d/64
    F, E, nodes, leaves = first_hits(d, B, h)
    assert F == E and Q(2532, 100000) < F+E < Q(2533, 100000)
    assert (nodes, leaves) == (3557, 202)
    print(f"d={d} B={B} internal={nodes} leaves={leaves} overlap={float(F+E):.12f}")
    for n, lo, hi, exponent in [(1, 2066, 2067, 274), (2, 3359, 3360, 549)]:
        S = odd_S(n, t, z)
        assert 1 < S < t and t/z**n > 10**exponent
        R = (1-2*a+2*n*(1-F))/(1+2*n*E)
        assert lo < 1000*R/S < hi
        nv = 2+2*n*(nodes+2*leaves+2)
        ne = 1+2*n*(2*nodes+3*leaves+6)
        print(f"m={2*n+1} vertices={nv} rods={ne} R/S={float(R/S):.12f} span>10^{exponent}")
        assert (nv, ne) == [(7928, 15453), (15854, 30905)][n-1]
    G, H, _, _ = first_hits(45, 1, h)
    assert G+H == 2/(1+h) > Q(1, 4)
    print(f"control: B=1 d=45 overlap={G+H}, fails the sufficient condition")
    assert G == H == 1/(1+h)
    # Integrate the direct bypass on the actual original table, without
    # using the general stage inequalities. For B=1, both rates are too high.
    tried = 0
    for n in range(1, 6):
        for even in (False, True):
            for T, Z in [(t, z), (Q(2), Q(2499, 10000)), (Q(101, 100), Q(1, 7))]:
                I = ([T*Z**(n-i) for i in range(n)] + ([T, 1] if even else [1])
                     + [Z**i for i in range(1, n+1)])
                D = [T*Z**n / v for v in I]
                assert len(D) == 2*n+1+even and all(v>0 for v in I+D)
                rates = [sum(row[1:])/row[0] for row in (I, D)]
                assert min(rates) > T
                if T == t:
                    assert (1-G)/H == h < T
                tried += 1
    print(f"PASS B=1 direct bypass, both rates above t on {tried} two-row tables")
    for k in range(3, 11):
        for n in [1, 2]:
            lo, rods_max = budgets(k, n)
            assert 1 < lo < 2*n+1 and lo < budgets(k+1, n)[0]
            if k == 10 and n == 2:
                assert lo == Q(1309632, 263425) > Q(497, 100) and rods_max > 5*10**14
            print(f"k={k:2d} m={2*n+1} floor={lo} ({float(lo):.6f}) rods<={rods_max}")
    print("PASS. All comparisons use integers and rationals. Decimals are for display.")


if __name__ == "__main__":
    example()
    finite()
