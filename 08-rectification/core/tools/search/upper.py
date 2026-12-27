"""Optional conic search for a cubic upper certificate on a prescribed mesh.

Run from the project root with python tools/search/upper.py --case critical
or add --full to solve on the supplied triangulation. No stored control
values are used. The exact verifier is the only acceptance criterion.
"""

import argparse
from fractions import Fraction
from itertools import product
import json
from math import ceil
import os
from pathlib import Path
import sys

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["RAYON_NUM_THREADS"] = "1"
import clarabel as cl
import numpy as np
import scipy.sparse as sp

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from verify import DATA, K, CRITICAL, EQUAL, controls, mesh, read, check_upper, require

TARGET = {"critical": Fraction("4.51234"), "equal": Fraction("1.96123")}


def geometry(tag, full):
    if full:
        # Reuse vertex positions and connectivity, not the certificate.
        data = read(DATA / (tag + "_upper.json"))
        return {k: data[k] for k in ("bands", "scale", "points", "faces", "degree")}
    b = list(CRITICAL if tag == "critical" else EQUAL)
    pts = [[x, y] for y in b for x in b]
    T = []
    for x, y in product(range(3), repeat=2):
        a = 4 * y + x
        T.extend(([a, a + 1, a + 4], [a + 1, a + 5, a + 4]))
    return dict(bands=b, scale=1, points=pts, faces=T, degree=3)


def derivative_cells(doc):
    """For a cubic there are six small positive triangles in each face.

    Taking differences across a small triangle gives exactly one of the
    Bernstein control matrices of the derivative. The other triangles in
    a visually subdivided drawing impose no additional constraints.
    """
    d = doc["degree"]
    p = doc["points"]
    cells = []
    xy = np.array(p, dtype=float) / doc["scale"]
    pos = np.empty((len(p) + len(doc["faces"]) * 7, 2))
    pos[: len(p)] = xy
    for (a, b, c), (blocks, count) in zip(doc["faces"], controls(doc["faces"], d, len(p))):
        origin = xy[a]
        dx, dy = (xy[b] - origin) / d, (xy[c] - origin) / d
        u = 0
        for i in range(d):
            for j in range(d - i):
                r, s, t = blocks[u]
                u += 1
                base = origin + i * dx + j * dy
                for v, z in ((r, base), (s, base + dx), (t, base + dy)):
                    if v >= len(p):
                        pos[v] = z
                cells.append([r, s, t])
    return pos[:count].copy(), np.array(cells, dtype=int)


def optimize(doc, verbose=False, bias=1.1e-10):
    hot, cold = mesh(doc)
    pos, cells = derivative_cells(doc)
    n = len(pos)
    vertices = pos[cells]
    ii, jj = (np.searchsorted(doc["bands"], vertices.mean(axis=1)) - 1).T
    k = np.array(K, float)
    ratios = k[:, ii] / k[:, jj]
    # At fixed derivatives the original matrix is affine in p/q after
    # division by q. The extreme conductivity ratios suffice for the search.
    lo = ratios.min(axis=0)
    hi = ratios.max(axis=0)
    ids = np.repeat(np.arange(len(cells)), 1 + (lo != hi).astype(int))
    pairs = np.column_stack((lo, hi)).ravel()[np.column_stack((lo > 0, lo != hi)).ravel()]
    h = np.sqrt(pairs)[:, None]
    N = len(h)
    local = np.concatenate([np.ones((len(cells), 3, 1)), vertices], axis=2)
    der = np.linalg.inv(local)[:, 1:, :]
    dx, dy = der[ids, 0], der[ids, 1]
    w = 1 / (np.linalg.norm(dx, axis=1) + np.linalg.norm(dy, axis=1))[:, None]
    # The Lorentz vector is (-Fx-Gy, -Fx+Gy, -h*Fy-Gx/h) up to a positive
    # common factor. Tighten the first component slightly before rounding.
    blocks = np.stack(
        [
            np.hstack([dx * w, dy * w]),
            np.hstack([dx * w, -dy * w]),
            np.hstack([h * dy * w, dx * w / h]),
        ],
        axis=1,
    )
    rows = 3 + np.repeat(np.arange(3 * N), 6)
    cols = np.repeat(np.hstack([cells[ids], cells[ids] + n]), 3, axis=0).ravel()
    A = sp.csc_matrix(
        (
            np.r_[1.0, 1.0, 1.0, blocks.ravel()],
            (np.r_[0, 1, 2, rows], np.r_[hot, cold, cold + n, cols]),
        ),
        shape=(3 + 3 * N, 2 * n),
    )
    A.eliminate_zeros()
    b = np.zeros(A.shape[0])
    b[0] = 1
    b[3::3] = -2 * bias
    q = np.zeros(2 * n)
    q[hot + n] = 1
    cones = [cl.ZeroConeT(3)] + [cl.SecondOrderConeT(3) for _ in range(N)]
    settings = cl.DefaultSettings()
    settings.verbose = verbose
    settings.max_threads = 1
    settings.tol_gap_abs = settings.tol_gap_rel = settings.tol_feas = 7.0e-11
    settings.max_iter = 150
    P = sp.csc_matrix((2 * n, 2 * n))
    print(f"{len(doc['faces'])} triangles, {n} controls, {N} cones", flush=True)
    weight = np.ravel(w)
    allowance = np.full(len(cells), bias)
    # Tighten only suspect Lorentz constraints if the approximate derivative
    # has a positive eigenvalue on a very small cell. Recheck all materials.
    for step in range(4):
        b[3::3] = -2 * allowance[ids]
        result = cl.DefaultSolver(P, q, A, b, cones, settings).solve()
        z = np.asarray(result.x)
        require(np.isfinite(z).all(), "no finite candidate")
        f, g = z[:n] - z[cold], z[n:] - z[n + cold]
        fx, fy = np.einsum("ijk,ik->ij", der, f[cells]).T
        gx, gy = np.einsum("ijk,ik->ij", der, g[cells]).T
        largest = (fx + gy + np.hypot(fx - gy, np.sqrt(ratios) * fy + gx / np.sqrt(ratios))).max(
            axis=0
        ) / 2
        print(
            f"Search {step + 1}: {result.status}, {result.obj_val:.12f}, "
            f"max local eigenvalue {np.max(largest):.4g}",
            flush=True,
        )
        if np.max(largest) < 1.0e-8:
            break
        np.maximum.at(
            allowance, ids, allowance[ids] * 1.05 + 3 * np.maximum(0.0, largest[ids]) * weight
        )
    return pos, f, g


def certify(doc, solution, target):
    hot, cold = mesh(doc)
    pos, f, g = solution
    x, y = pos.T
    L = doc["bands"][-1]
    # Subtract tau*(x,y-L) from the fields. A positive tau moves all
    # matrices towards the interior. The terminal ratio is exactly target
    # before rounding, and we prescribe the endpoints exactly afterwards.
    tau = (float(target) * f[hot] - g[hot]) / ((1 + float(target)) * L)
    left = f - tau * x
    right = g - tau * (y - L)
    require(left[hot] > 0, "bad normalization")
    scale = 10**14
    require(scale % target.denominator == 0, "target resolution")
    coeff = np.stack([left, right], axis=1) * (scale / left[hot])
    require(np.max(np.abs(coeff)) < 9e18, "coefficient overflow")
    rounded = np.rint(coeff).astype(np.int64).tolist()
    rounded[hot] = [scale, int(target * scale)]
    rounded[cold] = [0, 0]
    candidate = {**doc, "controls": rounded}
    q, tests, slack = check_upper(candidate)
    require(q == target, "terminal ratio mismatch")
    print(f"Exact check passed: {q} = {float(q):.9f}, {tests} matrix tests, integer slack {slack}")
    return candidate


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--case", choices=TARGET, default="critical")
    p.add_argument("--full", action="store_true", help="use the complete reference mesh")
    p.add_argument("--output", type=Path, help="write a NEW file after exact verification")
    p.add_argument("--verbose", action="store_true")
    p.add_argument("--bias", type=float, default=1.1e-10)
    p.add_argument("--target", type=Fraction, help="force an exact upper value if feasible")
    args = p.parse_args()
    tag = args.case
    doc = geometry(tag, args.full)
    sol = optimize(doc, args.verbose, args.bias)
    hot, _ = mesh(doc)
    raw = sol[2][hot] / sol[1][hot]
    target = args.target or (TARGET[tag] if args.full else Fraction(ceil(raw * 1.0e5) + 1, 100000))
    result = certify(doc, sol, target)
    if args.output:
        with args.output.open("x", encoding="utf-8") as f:
            json.dump(result, f, separators=(",", ":"))
            f.write("\n")


if __name__ == "__main__":
    main()
