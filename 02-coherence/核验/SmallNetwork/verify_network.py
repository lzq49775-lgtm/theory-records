"""Independent certificate for balanced integer-rate Markov networks.

Run python -B verify_network.py [rates.csv]. Python standard library only.
"""
import csv
import json
from hashlib import sha256
from io import StringIO
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path
import argparse

DEFAULT = Path(__file__).resolve().parents[2] / "08_Dominance" / "witness.csv"
D = 1 << 128     # grid denominator for the shift, in units of max exit rate
P = 1 << 512     # working precision for Routh rows


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read_rates(path):
    raw = path.read_bytes()
    with StringIO(raw.decode("utf-8-sig"), newline="") as src:
        rows = csv.reader(src)
        require(next(rows, None) == ["i", "j", "kij", "kji"], "unexpected CSV header")
        edges = [tuple(map(int, row)) for row in rows if row]
    vertices = set()
    for i, j, a, b in edges:
        require(0 <= i < j and min(a, b) > 0, "invalid edge or rate")
        vertices.update([i, j])
    n = len(vertices)
    require(n >= 4 and vertices == set(range(n)), "need consecutive labels starting at 0")
    K = [[0]*n for _ in range(n)]
    for i, j, a, b in edges:
        require(not K[i][j], "duplicate undirected edge")
        K[i][j], K[j][i] = a, b
        K[i][i] -= a
        K[j][j] -= b
    require(all(sum(row) == 0 for row in K), "row imbalance")
    require(all(sum(col) == 0 for col in zip(*K)), "stationary law is not uniform")
    seen, stack = {0}, [0]
    while stack:
        for j, value in enumerate(K[stack.pop()]):
            if value > 0 and j not in seen:
                seen.add(j)
                stack.append(j)
    require(seen == vertices, "disconnected graph")
    return K, edges, sha256(raw).hexdigest()


def determinant(K, z):
    """det(z I - K) by integer Bareiss elimination with row pivoting."""
    n = len(K)
    A = [[(z if i == j else 0) - K[i][j] for j in range(n)] for i in range(n)]
    sign = previous = 1
    for i in range(n-1):
        k = next((k for k in range(i, n) if A[k][i]), None)
        if k is None:
            return 0
        if k != i:
            A[k], A[i] = A[i], A[k]
            sign = -sign
        pivot = A[i][i]
        for k in range(i+1, n):
            for j in range(i+1, n):
                t = pivot*A[k][j] - A[k][i]*A[i][j]
                A[k][j], rem = divmod(t, previous)
                require(rem == 0, "nonexact Bareiss step")
        previous = pivot
    return sign*A[-1][-1]


def polynomial(K):
    """Interpolate at 0..n in the falling-factorial basis, then divide out z."""
    n = len(K)
    values = [determinant(K, z) for z in range(n+1)]
    a, basis = [0]*(n+1), [1]  # ascending powers here
    for i in range(n+1):
        coeff, rem = divmod(values[0], factorial(i))
        require(rem == 0, "nonintegral falling-factorial coefficient")
        for j, t in enumerate(basis):
            a[j] += coeff*t
        values = [y-x for x, y in zip(values, values[1:])]
        basis = [x-i*y for x, y in zip([0]+basis, basis+[0])]
    require(a[0] == 0 and a[1] != 0 and a[n] == 1, "stationary root or degree")
    require(sum(v*(-1)**j for j, v in enumerate(a)) == determinant(K, -1),
            "polynomial cross-check")
    return a[:0:-1]


def mul(a, b):
    p = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return min(p), max(p)


def sub(a, b):
    return a[0]-b[1], a[1]-b[0]


def normalize(row):
    M = max(abs(t) for box in row for t in box)
    if not M:
        raise ArithmeticError("zero Routh row")
    return [(x*P//M, -(-y*P//M)) for x, y in row]


def shifted(a, S, lo, hi):
    """Integer intervals for D^d p(S(z-h/D)), h in [lo,hi]."""
    d = len(a)-1
    lead = a[0]*S**d
    row = [(lead, lead)]
    for i in range(1, d+1):
        c = a[i]*S**(d-i)*D**i
        moved = [(D*x, D*y) for x, y in row] + [(c, c)]
        row = [moved[0]] + [sub(t, mul((lo, hi), u)) for t, u in zip(moved[1:], row)]
    return row


def sign(x):
    if x[0] > 0:
        return 1
    if x[1] < 0:
        return -1
    raise ArithmeticError("Routh pivot not separated from zero")


def routh(a, S, lo, hi, stop=0):
    """Positive rescaling of each row preserves first-column signs."""
    d = len(a)-1
    row = shifted(a, S, lo, hi)
    x, y = normalize(row[::2]), normalize(row[1::2])
    signs = [sign(x[0]), sign(y[0])]
    for degree in range(d-2, stop-1, -1):
        padded = y + [(0, 0)]*(len(x)-len(y))
        z = [sub(mul(y[0], x[j]), mul(x[0], padded[j])) for j in range(1, len(x))]
        if signs[-1] < 0:
            z = [(-h, -l) for l, h in z]
        x, y = y, normalize(z)
        signs.append(sign(y[0]))
    return signs, y, row[-1]


def count(a, S, h):
    signs, _, _ = routh(a, S, h, h)
    return sum(x != y for x, y in zip(signs, signs[1:])), "".join(
        "+" if x == 1 else "-" for x in signs)


def bracket(a, S, target):
    """Enclose the first shift whose right-half-plane count exceeds target."""
    lo, hi = 0, 3*D
    require(count(a, S, lo)[0] <= target < count(a, S, hi)[0], "bad initial count")
    while hi-lo > 16:
        mid = (hi+lo)//2
        for offset in (0, 1, -1, 2, -2, 3, -3):
            h = mid+offset
            try:
                n_right = count(a, S, h)[0]
            except ArithmeticError:
                continue
            if n_right <= target:
                lo = h
            else:
                hi = h
            break
        else:
            raise ArithmeticError("cannot isolate a regular shift")
    return lo, hi


def spectral(a, S):
    l, h = bracket(a, S, 0)
    u, v = bracket(a, S, 2)
    checks = [count(a, S, b) for b in (l, h, u, v)]
    require([q[0] for q in checks[:3]] == [0, 2, 2] and checks[3][0] > 2
            and 0 < l < h < u < v, "no isolated leading pair")
    _, quad, constant = routh(a, S, l, h, stop=2)
    sign(constant)  # no real root anywhere in the first strip
    A, B = quad
    require(sign(A) == sign(B), "invalid quadratic frequency interval")
    t = [S*S*Q(b, a0) for b in B for a0 in A]
    return ((Q(l*S, D), Q(h*S, D)), (min(t), max(t)), (Q(u*S, D), Q(v*S, D)),
            dict(grid_denominator=D, max_exit_rate=S, shifts=[l, h, u, v],
                 right_counts=[q[0] for q in checks], first_columns=[q[1] for q in checks]))


def log_small(x, n=384):
    """log x from the positive series for -log(1-t), where t=1-1/x."""
    require(1 <= x <= 4, "log interval")
    t = 1-1/x
    lo = Q(0)
    for i in range(n, 0, -1):
        lo = t*(Q(1, i)+lo)
    return lo, lo + t**(n+1)/((n+1)*(1-t))


def entropy(edges, n):
    log4 = log_small(Q(4))
    scale = 10**48
    lo = hi = 0
    for _, _, a, b in edges:
        if a == b:
            continue
        x = Q(max(a, b), min(a, b))
        k = (x.numerator.bit_length()-x.denominator.bit_length())//2
        if x < 4**k:
            k -= 1
        l, h = log_small(x/4**k)
        lo += (abs(a-b)*scale*(l + k*log4[0])).__floor__()
        hi += (abs(a-b)*scale*(h + k*log4[1])).__ceil__()
    return Q(lo, scale*n), Q(hi, scale*n)


def visibility(K):
    """Residues of exact determinants of both Krylov matrices per state."""
    def residue(M, i):
        n = len(M)
        v = [int(j == i) for j in range(n)]
        rows = [v]
        for _ in range(n-1):
            v = [sum(a*b for a, b in zip(row, v)) for row in M]
            rows.append(v)
        return ((-1)**n * determinant(rows, 0)) % 101
    T = list(zip(*K))
    return [[residue(K, i), residue(T, i)] for i in range(len(K))]


def sqrt_box(t):
    scale = 10**40
    a, b = [isqrt(int(q*scale*scale)) for q in t]
    return Q(a, scale), Q(b+1, scale)


def show(t, digits=18):
    s = 10**digits
    require(0 <= t[0] <= t[1], "invalid interval")
    def fmt(a):
        i, j = divmod(a, s)
        return str(i) + "." + str(j).zfill(digits)
    return [fmt((s*t[0]).__floor__()), fmt((s*t[1]).__ceil__())]


def verify(path):
    K, edges, digest = read_rates(path)
    n = len(K)
    a = polynomial(K)
    r, t, other, proof = spectral(a, max(-K[i][i] for i in range(n)))
    sig = entropy(edges, n)
    omega = sqrt_box(t)
    rho = omega[0]/r[1], omega[1]/r[0]
    Y = sig[0]*r[0]/t[1], sig[1]*r[1]/t[0]
    ratio = other[0]/r[1], other[1]/r[0]
    require(rho[0] > 1, "strict coherence > 1 not certified")
    require(Y[1] < 1, "strict entropy ratio < 1 not certified")
    require(ratio[0] > 1, "strict dominance not certified")
    residues = visibility(K)
    return dict(status="PASS", rates_sha256=digest, states=n, undirected_edges=len(edges),
                min_rate=min(min(e[2:]) for e in edges), max_rate=max(max(e[2:]) for e in edges),
                uniform_stationary=True, connected=True, strictly_dominant_simple_pair=True,
                intervals=dict(r=show(r), omega_squared=show(t), omega=show(omega),
                               next_decay=show(other), next_over_r=show(ratio),
                               spectral_gap=show(sub(other, r)),
                               sigma=show(sig), rho=show(rho), Y=show(Y)),
                reduced_charpoly_descending=a, routh=proof,
                krylov_determinants_mod_101=residues,
                visible_singletons_certified=[i for i, pair in enumerate(residues) if all(pair)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", nargs="?", type=Path, default=DEFAULT)
    print(json.dumps(verify(parser.parse_args().csv), indent=2))
