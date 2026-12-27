"""Reproduce the illustrative endpoint spectra, using only Python's standard library.

The Lean proof establishes the optimum by compactness. This separate numerical
calculation locates the maximizer via two monotone scalar equations.
"""
from math import exp, log


def decreasing_zero(f, left, right):
    assert f(left) > 0 and f(right) < 0
    for _ in range(85):
        mid = (left + right) / 2
        if f(mid) > 0:
            left = mid
        else:
            right = mid
    return (left + right) / 2


def optimum(k):
    """Time unit is the slowest relaxation time. k is the fast/slow rate ratio."""
    assert k > 1
    stationarity = lambda t: k * exp(-(k - 1)*t) + (k - 1)*exp(-k*t) - 1
    right = 1.0
    while stationarity(right) >= 0:
        right *= 2
    t = decreasing_zero(stationarity, 0, right)
    x, y = exp(-t), exp(-k*t)
    def derivative_test(v):
        return (1+y)*(1-2*v**k)**2 - (1+x)*k*v**(k-1)*(2*v-1)**2
    v = decreasing_zero(derivative_test, .5, 2**(-1/k))
    w = -log(v)
    a, b = 2*v-1, 1-2*v**k
    d = a*(1+x) + b*(1+y)
    p = b*(1+y)/d
    value = a*b*(x-y)/d
    def relax(s):
        return p*exp(-s)+(1-p)*exp(-k*s)
    def gap(s):
        return relax(s) - 2*relax(s+w)
    assert 0 < p < 1 and log(2)/k < w < log(2)
    assert abs(gap(0) - value) < 1e-12 and abs(gap(t) + value) < 1e-12
    return w, t, p, value


if __name__ == "__main__":
    print("kappa       wait       peak     slow_p       margin")
    for k in (1.1, 2, 3, 4, 5, 10, 100, 1000):
        w, t, p, value = optimum(k)
        print(f"{k:5} {w:10.6f} {t:10.6f} {p:10.6f} {value:12.6%}")
