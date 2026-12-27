"""Independent fixed-spectrum, fixed-time checks by piecewise linear control LP."""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
import scipy
from scipy.optimize import brentq, linprog


def solve(P, rates, weights, t):
    decay = np.exp(-rates*t)

    def modal(w):
        def lobe(d):
            h = min(d/2, 1/P)
            return P/rates*np.expm1(-rates*h)*np.expm1(-rates*(d-h))
        return lobe(w)-np.exp(-rates*w)*lobe(1-w)

    w = brentq(lambda u: (weights*(1+decay)) @ modal(u), 0, 1, xtol=1e-14)
    ref = weights @ modal(w)
    assert ref > 0 and abs(ref + (weights*decay) @ modal(w)) < 1e-11

    # Include the corner ages but leave every nodal value free in [-1,1].
    d, e = min(w/2, 1/P), min((1-w)/2, 1/P)
    raw = sorted([*np.linspace(0, 1, 49), d, w-d, w, w+e, 1-e])
    nodes = np.array([x for i, x in enumerate(raw) if i == 0 or x-raw[i-1] > 1e-12])
    n = len(nodes)
    widths = np.diff(nodes)
    # Integrate each of the two linear basis functions per cell against g(s)
    # using Gauss-Legendre quadrature, independent of the lobe formula.
    q, weights_q = np.polynomial.legendre.leggauss(12)
    f = (1+q)/2
    ages = nodes[:-1, None] + widths[:, None]*f
    kernel = rates[:, None, None]*np.exp(-rates[:, None, None]*ages)
    def row(p):
        g = np.einsum('i,ijk->jk', p, kernel)
        result = np.zeros(n+1)
        result[:-2] += widths*(g @ (weights_q*(1-f)/2))
        result[1:-1] += widths*(g @ (weights_q*f/2))
        return result
    left, right = -row(weights), row(weights*decay)
    left[-1] = right[-1] = 1
    diff = np.diff(np.eye(n+1)[:n], axis=0)
    res = linprog(np.r_[np.zeros(n), -1],
                  A_ub=np.vstack([left, right, diff, -diff]),
                  b_ub=np.r_[0, 0, P*widths, P*widths],
                  bounds=[(0,0)] + [(-1,1)]*(n-2) + [(0,0), (None,None)],
                  method='highs-ds',
                  options={"primal_feasibility_tolerance": 1e-9,
                           "dual_feasibility_tolerance": 1e-9})
    if not res.success:
        raise RuntimeError(res.message)
    assert -res.fun > 0
    return abs(-res.fun-ref), ref


if __name__ == "__main__":
    print("numpy", np.__version__, "scipy", scipy.__version__)
    rng = np.random.default_rng(20261226)
    rows = []
    for budget in (0.25, 1.8, 2, 3, 6, 16, 100):
        for nmodes in (2, 3, 5, 8):
            for t in (0.025, 0.12, 0.65):
                rates = np.r_[0.8, 12, np.exp(rng.uniform(-1.8, 3.5, nmodes-2))]
                weights = rng.uniform(.2, 1, nmodes)
                rows.append(solve(budget, rates, weights/weights.sum(), t))
    err, ref = np.array(rows).T
    print("fixed-spectrum, fixed-time LP cases =", len(rows))
    print("max absolute discrepancy = %.7g" % max(err))
    print("max relative discrepancy = %.7g" % max(err/ref))
    print("min positive reference = %.7g" % min(ref))
    assert max(err) < 1e-8 and max(err/ref) < 1e-5
