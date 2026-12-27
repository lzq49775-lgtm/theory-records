"""Two monotone baths. Python 3.10+, standard library. All times are dimensionless.
Design for two specified rates, with optional fixed slow heat capacity fraction.
Decimal bisection gives numerical values, not interval certificates.
"""
from decimal import Decimal as D, localcontext, getcontext
import argparse
import json


def _solve(P, a, b, prec, slow):
    if not (P.is_finite() and a.is_finite() and b.is_finite()
            and P > 1 and 0 < a < b):
        raise ValueError("Require finite P > 1 and 0 < a < b.")
    d = 1/P

    def bisect(lo, hi, f):
        if not f(lo) < 0 < f(hi):
            raise ArithmeticError("Cannot resolve the bracket. Increase digits or rescale.")
        for _ in range(8*getcontext().prec+128):
            mid = (lo+hi)/2
            if hi-lo <= abs(mid)*D(10)**(-prec-12):
                return mid
            if mid in (lo, hi):
                raise ArithmeticError("Bisection lost resolution. Increase digits.")
            if f(mid) > 0:
                hi = mid
            else:
                lo = mid
        raise ArithmeticError("Bisection did not resolve the relative bracket.")

    def j(lam, width):
        return 1 - (-lam*width).exp()

    def ratio(width):
        return j(b, width)/j(a, width)

    offset = (ratio(d)/ratio(1-d)).ln() / (b-a)
    r = a/b
    if not 0 < r < 1:
        raise ArithmeticError("Rate ratio unresolved. Increase digits.")

    def timeeq(s):
        return r-(1-r)*(-s).exp()-(-(1-r)*s).exp()

    top = D(2)
    for _ in range(4096):
        if timeeq(top) > 0:
            break
        top *= 2
    else:
        raise ArithmeticError("Observation root could not be bracketed.")
    t = bisect(D(0), top, timeeq)/b
    x, y = (-a*t).exp(), (-b*t).exp()

    def coeff(lam):
        S = j(lam, 1)
        C = j(lam, 1-d) + j(lam, d)*(-lam*offset).exp()
        return (S/(lam*d), C/(lam*d), (C/S).ln()/lam)

    sa, ca, ua = coeff(a)
    sb, cb, ub = coeff(b)

    def data(u):
        aa, bb = ca*(-a*u).exp(), cb*(-b*u).exp()
        return aa-sa, sb-bb, a*aa, b*bb

    def eq(u):
        A, B, da, db = data(u)
        if slow is not None:
            return (1-slow)*(1+y)*B - slow*(1+x)*A
        return (1+y)*da*B**2 - (1+x)*db*A**2

    u = bisect(ub, ua, eq)
    w = u+offset
    A, B, _, _ = data(u)
    if not (0 < u < d and 0 < w < 1-d and A > 0 and B > 0):
        raise ArithmeticError("Failed feasibility check. Increase digits or rescale.")
    p = slow if slow is not None else B*(1+y)/(A*(1+x)+B*(1+y))
    m = A*B*(x-y)/(A*(1+x)+B*(1+y))
    # An independent forward calculation with the three physical cooling segments.
    def check(lam):
        def avg(start, length):
            return (-lam*start).exp()*j(lam, length)/(lam*d)
        return avg(D(0), u) + avg(1-d+u, d-u) - avg(w, d)
    za, zb = check(a), check(b)
    initial = p*za + (1-p)*zb
    reverse = -p*za*x - (1-p)*zb*y
    if not (0 < p < 1 and m > 0 and
            max(abs(initial-m), abs(reverse-m)) < m*D(10)**(-prec)):
        raise ArithmeticError("Lost accuracy. Increase digits or rescale.")
    age = (b/a).ln()/(b-a)
    width = (-a*age).exp()-(-b*age).exp()
    X, Y = (1+x).sqrt(), (1+y).sqrt()
    ceiling = width*(X-Y)/(X+Y)
    if m > ceiling + D(10)**(-prec):
        raise ArithmeticError("Band bound failed.")
    return dict(P=P, a=a, b=b, p=p, q=u*P, u=u, w=w, t=t, margin=m,
                band_sup=ceiling, A_start_2=1-u, A_end_1=d-u,
                B_start=1-w-d, B_end=1-w)


def design(P, a, b, digits=25, *, slow=None):
    """Return Decimal values. A,B schedule fields use forward time in [0,1]."""
    if not isinstance(digits, int) or not 10 <= digits <= 500:
        raise ValueError("digits must be an integer from 10 to 500.")
    with localcontext() as ctx:
        args = tuple(D(str(z)) for z in (P, a, b))
        if not all(x.is_finite() for x in args):
            raise ValueError("Only finite inputs are supported.")
        if slow is not None:
            slow = D(str(slow))
            if not slow.is_finite() or not 0 < slow < 1:
                raise ValueError("Slow fraction must be strictly between 0 and 1.")
        scale = max(abs(x.adjusted()) for x in args)
        if scale > 500:
            raise ValueError("Outside the tested numerical range. Rescale the rates.")
        ctx.prec = digits*2+16+scale
        sol = _solve(*args, digits, slow)
        ctx.prec = digits
        return {k: +v for k, v in sol.items()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("P", nargs="?", default="4", help="max speed of each bath")
    parser.add_argument("a", nargs="?", default="1")
    parser.add_argument("b", nargs="?", default="16")
    parser.add_argument("--digits", type=int, default=25)
    parser.add_argument("--slow", help="fix the slow heat capacity fraction in (0,1)")
    args = parser.parse_args()
    print(json.dumps(design(args.P, args.a, args.b, args.digits, slow=args.slow),
                     default=str, indent=2))
