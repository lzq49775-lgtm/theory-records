"""Optional numerical search for lower witnesses in Section 19.

Build a small positive array by SLSQP, successively interpolate larger
arrays and improve them with L-BFGS using a reverse sweep of the flow
recurrence. Accept the final design only after conversion to rational
coordinates and exact reconstruction in rebuild.py and verify.py.
"""

import argparse
import csv
from fractions import Fraction
from math import ceil
import os
from pathlib import Path
import sys

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
import numpy as np
from scipy.interpolate import RectBivariateSpline
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from verify import check_lower, require
from rebuild import from_points


def flow(X, S, lo, l, detail=0):
    """Reverse and forward flow balance at each split, followed by all exits."""
    m, n = np.array(X.shape) - 1
    L = lo + 1 + l
    d = (L - X[m, 0]) / (1 + l - S[m, 0] + lo / 64)
    b = X[:, n] / l
    e = (1 + l - (X[:, n] - lo) / 64) / (1 + lo / 64)
    c = np.diff(X, axis=1) / (np.diff(S, axis=1) * 64)
    a = np.concatenate(
        [X[[0], :-1] / S[[0], :-1], np.diff(X[:, :-1], axis=0) / np.diff(S[:, :-1], axis=0)], axis=0
    )
    x, y = np.zeros_like(c), np.zeros_like(a)
    for j in range(m, -1, -1):
        for i in range(n):
            rev = x[j, i - 1] if i else 0
            fwd = c[j, i - 1] * rev if i else 0
            old = y[j + 1, i] if j < m else int(i == 0)
            prev = a[j + 1, i] if j < m else d
            y[j, i] = ((prev - c[j, i]) * old + c[j, i] * rev - fwd) / (a[j, i] - c[j, i])
            x[j, i] = rev + y[j, i] - old
    z = x[:, n - 1] * (e - c[:, n - 1]) / (b - e)
    w = z + x[:, n - 1]
    R = (d + sum(e * w)) / (1 + sum(w))
    if not detail:
        return R
    if detail == 2:
        return x, y, z, w, c, a, d, b, e, R
    constraints = np.r_[
        np.diff(S, axis=1).ravel() - 0.00001 * l,
        np.diff(S[:, :-1], axis=0).ravel() - 0.00001 * l,
        c.ravel(),
        (a - c).ravel(),
        (b - e).ravel(),
        e - c[:, -1],
        x.ravel(),
        y.ravel(),
        lo - X[m, 0],
        lo + 64 - X[:, n],
        X[:, n] - lo,
        X[m, 0] + (1 + l - S[m, 0]) * d - lo,
    ]
    return R, constraints


def make(m, n, lo, l):
    p, shift, Z, dy, dx = (
        (11.46, 0.417, 32.3, 0.067, 1.32) if l == 4 else (0.57, 0.115, 2.57, 0.022, 1.8)
    )
    u, v = np.meshgrid(np.linspace(0, 1, n + 1), np.linspace(0, 1, m + 1))
    t = np.log(l / (l - shift))
    S = l * np.exp((-t + dy / l * v) * (1 - u))
    X = p * np.exp(np.log(Z / p) * u + dy / l * v * (1 - u) * dx + 0.013 * v * u)
    return X, S


def seed_array(m, n, lo, l):
    X0, S0 = make(m, n, lo, l)
    facX = X0 * 0.06
    facS = (l - S0[:, :-1]) * 0.1
    P = X0.size
    Q = S0.size - m - 1

    def unpack(t):
        X = X0 + facX * t[:P].reshape(X0.shape)
        S = S0.copy()
        S[:, :-1] += facS * t[P:].reshape(facS.shape)
        return X, S

    def fn(t, j):
        a, b = flow(*unpack(t), lo, l, 1)
        return -a if j == 0 else b

    start = np.zeros(P + Q)
    ans = minimize(
        lambda t: fn(t, 0),
        start,
        method="SLSQP",
        constraints=[dict(type="ineq", fun=lambda t: fn(t, 1))],
        options=dict(maxiter=400, ftol=2e-13),
    )
    X, S = unpack(ans.x)
    print("test", lo, m, n, ans.success, ans.message, ans.nit, -ans.fun, min(fn(ans.x, 1)), flush=True)
    require(min(fn(ans.x, 1)) > -1.0e-7, "initial feasibility")
    return X, S


def obj(X, S, lo, l, valid=True):
    """Differentiate through the local splits in reverse traversal order."""
    m, n = np.array(X.shape) - 1
    x, y, z, w, c, a, d, b, e, R = flow(X, S, lo, l, 2)
    if (
        valid
        and min(
            np.min(a - c),
            np.min(x),
            np.min(y),
            np.min(z),
            np.min(np.diff(S[:, :-1], axis=0)),
            np.min(np.diff(S, axis=1)),
            np.min(c),
            np.min(b - e),
            lo - X[m, 0],
            np.min(X[:, n] - lo),
            lo + 64 - np.max(X),
        )
        < 1e-9
    ):
        return -100.0, np.zeros_like(X), np.zeros_like(S)
    dz = (e - R) / (b - e)
    dd = 1.0
    de = w * (b - R) / (b - e)
    db = -dz * z
    dc = np.zeros_like(c)
    da = np.zeros_like(a)
    gy = np.zeros_like(y)
    dc[:, n - 1] = -dz * x[:, n - 1]
    for j in range(m + 1):
        dx = dz[j] * (b[j] - c[j, n - 1])
        for i in range(n - 1, -1, -1):
            t = (dx + gy[j, i]) / (a[j, i] - c[j, i])
            da[j, i] -= t * y[j, i]
            dc[j, i] += t * x[j, i]
            if j < m:
                da[j + 1, i] += t * y[j + 1, i]
                gy[j + 1, i] += t * (a[j + 1, i] - c[j, i]) - dx
            elif i == 0:
                dd += t
            if i > 0:
                dc[j, i - 1] -= t * x[j, i - 1]
                dx += t * (c[j, i] - c[j, i - 1])
    AX = np.zeros_like(X)
    AS = np.zeros_like(X)
    AX[m, 0] = -dd / (1 + l - S[m, 0] + lo / 64)
    AS[m, 0] = -AX[m, 0] * d
    AX[:, n] = db / l - de / (64 + lo)
    q = dc / (np.diff(S, axis=1) * 64)
    AX[:, 1:] += q
    AX[:, :-1] -= q
    q = -q * c * 64
    AS[:, 1:] += q
    AS[:, :-1] -= q
    t = da / np.diff(S[:, :-1], axis=0, prepend=np.zeros((1, n)))
    AX[:, :-1] += t
    AX[:-1, :-1] -= t[1:]
    t = -t * a
    AS[:, :-1] += t
    AS[:-1, :-1] -= t[1:]
    return R, AX / (1 + sum(w)), AS / (1 + sum(w))


def stretch(res, m, n, lo, l):
    u, v = np.linspace(0, 1, m + 1), np.linspace(0, 1, n + 1)
    X, S = res
    a, b = np.array(X.shape) - 1

    def sample(x, internal=False):
        return RectBivariateSpline(
            np.linspace(0, 1, a + 1), np.linspace(0, 1, b + 1), x, kx=min(a, 2), ky=min(b, 2)
        )(u, v)

    if n > b:
        xg = np.linspace(0, 1, a + 1)
        yg = np.linspace(0, 1, b + 1)
        for h in [0.10, 0.05, 0.02, 0.0, -0.04, -0.1]:
            nm = (b - 1 + h) / b
            zo = np.linspace(0, nm, n)
            U = np.zeros((m + 1, n + 1))
            V = U.copy()
            for Q, W in [(X, U), (S, V)]:
                ext = np.log(Q.copy())
                ext[:, -1] = 2 * ext[:, -2] - ext[:, -3]
                fn = RectBivariateSpline(xg, yg, ext, kx=min(a, 2), ky=min(b, 2))
                W[:, :-1] = np.exp(fn(u, zo))
            U[:, -1] = sample(X)[:, -1]
            V[:, -1] = l
            if obj(U, V, lo, l)[0] > 1:
                return U, V
        X2 = X.copy()
        S2 = S.copy()
        X2[:, -1] = X2[:, -2] ** 2 / X2[:, -3]
        S2[:, -1] = S2[:, -2] ** 2 / S2[:, -3]
        Xn = np.exp(sample(np.log(X2)))
        Sn = np.exp(sample(np.log(S2)))
        Xn[:, -1] = sample(X)[:, -1]
        Sn[:, -1] = l
        for v0 in np.arange(n - 1, 0, -1):
            if (Sn[:, v0] >= l).any():
                Sn[:, v0] = (Sn[:, v0 + 1] + Sn[:, v0 - 1]) * 0.5
        for scale in [0.0, 0.25, 0.5, 0.75, 1.0]:
            X1 = Xn * (1 - scale) + np.exp(sample(np.log(X))) * scale
            S1 = Sn * (1 - scale) + sample(S) * scale
            if obj(X1, S1, lo, l)[0] > 1:
                return X1, S1
    return np.exp(sample(np.log(X))), sample(S)


def improve(m, n, lo, l, seed, its=500):
    X, S = stretch(seed, m, n, lo, l)
    S[:, -1] = l
    P = X.size
    facx = X.copy() * 0.025
    facx[:, -1] *= 2
    facs = (l - S[:, :-1]) * 0.08
    q = np.zeros(P + facs.size)

    def unpack(t):
        XX = X + facx * t[:P].reshape(X.shape)
        SS = S.copy()
        SS[:, :-1] += facs * t[P:].reshape(facs.shape)
        return XX, SS

    def cost(t):
        XX, SS = unpack(t)
        R, dx, ds = obj(XX, SS, lo, l)
        return -R, -np.r_[(dx * facx).ravel(), (ds[:, :-1] * facs).ravel()]

    ans = minimize(
        cost,
        q,
        method="L-BFGS-B",
        jac=True,
        options=dict(maxiter=its, ftol=1e-15, gtol=5e-11, maxls=60, maxcor=40),
    )
    Xn, Sn = unpack(ans.x)
    R, g = flow(Xn, Sn, lo, l, 1)
    print(
        f"{m + 1}x{n + 1}",
        "initial",
        -cost(q)[0],
        ans.nit,
        ans.nfev,
        "R",
        R,
        "min",
        min(g),
        "grad",
        np.linalg.norm(ans.jac),
        flush=True,
    )
    require(min(g) > 0, "array infeasible before rounding")
    return Xn, Sn


def exact(tag, X, S, lo, l):
    # Round to a 1e-5 grid. At the last column one extra inequality
    # prevents the incoming horizontal rate from exceeding the exit rate.
    scale = 100000
    m, n = (a - 1 for a in X.shape)

    def rd(x):
        return Fraction(round(float(x) * scale), scale)

    pairs = {(j, i): (rd(X[j, i]), rd(S[j, i])) for j, i in np.ndindex(X.shape)}
    for j in range(m + 1):
        x, s = pairs[j, n - 1]
        Xend, send = pairs[j, n]
        r = 64 * (l - s) / (64 + lo)
        cap = (x + (64 * (l + 1) + lo) * r) / (1 + r)
        if Xend >= cap:
            pairs[j, n] = (Fraction(ceil(cap * scale) - 1, scale), send)
    data = from_points(tag, pairs, m, n)
    q, weights = check_lower(data)
    print(f"Exact lower design: {float(q):.12f}, {len(weights)} rods, {len(data['nodes'])} nodes")
    return pairs, q


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--case", choices=["critical", "equal"], default="critical")
    p.add_argument("--full", action="store_true", help="refine through the 17 by 25 array")
    p.add_argument("--output", type=Path, help="write a NEW coordinate CSV after the exact checks")
    args = p.parse_args()
    lo, l = (16, 4) if args.case == "critical" else (1, 1)
    xy = seed_array(2, 3, lo, l)
    if args.full:
        sizes = [(2, 4), (3, 4), (3, 5), (4, 6), (6, 8)]
        if args.case == "critical":
            sizes += [(6, 9), (7, 10), (8, 12), (10, 14)]
        else:
            sizes += [(8, 12)]
        for m, n in sizes + [(12, 16), (16, 24)]:
            xy = improve(m, n, lo, l, xy)
    pairs, q = exact(args.case, *xy, lo, l)
    if args.full:
        goal = Fraction("4.506194" if args.case == "critical" else "1.960894")
        require(q > goal, "feasible but below reference threshold")
    if args.output:
        with args.output.open("x", encoding="utf-8", newline="") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(["row", "column", "100000_X", "100000_s"])
            for (j, i), (x, s) in sorted(pairs.items()):
                writer.writerow([j, i, int(x * 100000), int(s * 100000)])


if __name__ == "__main__":
    main()
