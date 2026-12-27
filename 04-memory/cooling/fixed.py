"""Find the optimal cooling schedule at one requested time for a given sample.
Moderate inputs, double precision. Requires NumPy and SciPy.
"""
import numpy as np
from scipy.optimize import brentq


def schedule(P, rates, fractions, t):
    """Return the optimal two temperatures as full-speed windows in forward time."""
    lam, p = (np.asarray(x, dtype=float) for x in (rates, fractions))
    if (not np.isfinite(P) or P <= 1 or not np.isfinite(t) or t <= 0 or
        lam.ndim != 1 or p.shape != lam.shape or np.unique(lam).size < 2 or
        not np.all(np.isfinite(lam)) or not np.all(lam > 0) or
        not np.all(p > 0) or abs(p.sum()-1) > 2e-13):
        raise ValueError("Need finite P>1, t>0, distinct positive rates and positive weights summing to 1.")
    d = 1/P
    r = np.exp(-lam*t)
    if not 0 < min(r) < max(r) < 1:
        raise ArithmeticError("Decay factors outside floating point resolution.")

    def window(c, length):
        weights = -p*np.expm1(-lam*length)
        def residual(z):
            return float((weights*(r-c)) @ np.exp(-(lam-min(lam))*z))
        if residual(0) >= 0:
            return 0.
        if residual(1-length) <= 0:
            return 1-length
        return brentq(residual, 0., 1-length, xtol=1e-15)

    def values(c):
        u, w = window(c, 1-d), window(c, d)
        def segment(z, h):
            return -P*np.expm1(-lam*h)*np.exp(-lam*z)/lam
        gap = segment(0., u) + segment(1-d+u, d-u) - segment(w, d)
        return float(p@gap), float(-(p*r)@gap), u, w
    def f(c):
        initial, reverse, _, _ = values(c)
        return initial-reverse
    c = brentq(f, min(r), max(r), xtol=1.e-15)
    initial, reverse, u, w = values(c)
    m = min(initial, reverse)
    if m <= 0 or abs(initial-reverse) > 2.e-8*m or not (0 < u < d and 0 < w < 1-d):
        raise ArithmeticError("Unreliable result. Use moderate rates and budgets.")
    return dict(margin=m, t=t, c=c, u=u, w=w,
                A=((0., d-u), (1-u, 1.)), B=((1-w-d, 1-w),))


if __name__ == "__main__":
    print(schedule(4, [1,4,16], [.3,.2,.5], .25))
