"""Exact necessary tests for four full half-cycles starting on.

No permission to assume that passing a finite noisy-data test proves feasibility.
At zero readout error, unrestricted affine bias and no positive swing floor, the
test is necessary and sufficient. Inputs are read as decimal or fraction text.
"""
from fractions import Fraction as F


def screen4(D, delta):
    """D contains four signed increments. delta is the endpoint error in K."""
    d1, d2, d3, d4 = (F(str(x)) for x in D)
    d = F(str(delta))
    if d < 0:
        raise ValueError("negative endpoint tolerance")
    A, B, C = d1 - d3, d4 - d2, d2 + d3
    if A + 4*d <= 0 or B + 4*d <= 0:
        return "increment order"
    if A - B + 6*d <= 0:
        return "four-switch contrast"
    sites = [F(1, 4), F(1, 2), F(3, 4)]
    if 0 < B < A:
        sites.append(B / A)
    for r in sites:
        h = 2/r + r/(1-r)
        b = -2/r**2 + 1/(1-r)**2
        a = h - r*b
        norm = sum(map(abs, (a, 1-a+b, -2-a-b, 1+a-b, b)))
        if C - a*A - b*B + d*norm < 0:
            return "four-switch convexity"
    return None
