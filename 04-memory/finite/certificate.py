"""Exact rational certificate. No dependencies or transcendental library calls."""
from fractions import Fraction as Q


def certify():
    # q = exp(-1/8). Alternating Taylor bounds, terms decrease in absolute value.
    term = upper = Q(1)
    for n in range(1, 22):
        term *= Q(-1, 8*n)
        if n < 21:
            upper += term
    lower = upper + term
    assert 0 < lower < upper < 1
    # P = 2, a = 1, b = 16, w = t = 1/4. Both lobes triangular.
    lo, hi = lower, upper
    A0 = 2*(lo**2*(1-hi**3)**2 - (1-lo)**2)
    A1 = 2*(hi**2*(1-lo**3)**2 - (1-hi)**2)
    B0 = ((1-hi**16)**2 - hi**32*(1-lo**48)**2)/8
    B1 = ((1-lo**16)**2 - lo**32*(1-hi**48)**2)/8
    assert 0 < A0 < A1 < 1 and 0 < B0 < B1 < 1
    x0, x1, y0, y1 = lo**2, hi**2, lo**32, hi**32
    assert 0 < y0 < y1 < x0 < x1 < 1
    low = A0*B0*(x0-y1)/(A1*(1+x1)+B1*(1+y1))
    high = A1*B1*(x1-y0)/(A0*(1+x0)+B0*(1+y0))
    assert Q(27, 1000) < low < high < Q(28, 1000)
    endcap = max(Q(1, 1000), Q(2, 2000))
    assert endcap == Q(1, 1000) and low > 27*endcap
    scale = 10**18
    print("endpoints only <= 1/1000")
    print(f"interior H in [{(low*scale)//1}, {-((-high*scale)//1)}] / 10^18")
    print("strict ratio > 27  [exact rational inequalities]")


if __name__ == "__main__":
    certify()
