"""Exact integer certificate for strict convexity of each branch term in log coordinates.

Run python -B hessian.py.  SymPy is used for polynomial arithmetic only.
The sign tests also quantify a lower bound on the smallest eigenvalue.
"""
from fractions import Fraction
from math import comb, prod
import sympy as sy

x, lam, A, j, k = variables = sy.symbols("x lam A j k")


def numerators(s):
    # In the actual secant curve, x A' = s*x*j and x j' = k-2*j.
    # k is never differentiated in these second derivatives.
    def X(v):
        return x*v.diff(x) + s*x*j*v.diff(A) + (k-2*j)*v.diff(j)

    def U(v):
        return lam*v.diff(lam)

    D = 1+lam+s*lam*x*A
    P = s*A*(1+lam)*(1+s*lam*x)/D

    def poly(v):
        return sy.Poly(sy.cancel(v), *variables, domain=sy.ZZ)

    h11 = poly(D**3*X(X(P))/x)
    h12 = poly(D**3*X(U(P))/(lam*x))
    h22 = poly(D**3*U(U(P))/(lam*x))
    det = h11*h22 - h12**2*poly(lam)
    tr = h11 + h22*poly(lam)
    return {"h22": h22, "det": det, "tr": tr}


def bounds(P, box):
    degrees = P.degree_list()
    terms = {indices: int(v) for indices, v in P.terms()}
    # For each variable substitute (a+b*t)/(1000*(1+t)) and
    # multiply the polynomial by (1000*(1+t))**degree.
    for i, ((a, b), n) in enumerate(zip(box, degrees)):
        new = {}
        for indices, v in terms.items():
            di = indices[i]
            for p in range(di+1):
                c = v*comb(di, p)*a**(di-p)*b**p*1000**(n-di)
                for q in range(n-di+1):
                    key = indices[:i]+(p+q,)+indices[i+1:]
                    new[key] = new.get(key, 0) + c*comb(n-di, q)
        terms = new
    count = prod(n+1 for n in degrees)
    if len(terms) != count:
        raise AssertionError("Incomplete coefficient tensor")
    values = [
        Fraction(v, 1000**sum(degrees)*prod(comb(n, p) for n, p in zip(degrees, key)))
        for key, v in terms.items()
    ]
    lo, hi = min(values), max(values)
    print(degrees, "coefficients", count, "min", lo, "max", hi)
    return lo, hi


def main():
    print("SymPy", sy.__version__)
    for s in (1, -1):
        box = [(0,590 if s == 1 else 830), (0,1000),
               (442,500) if s == 1 else (500,558),
               (80,100) if s == 1 else (66,84),
               (160,198) if s == 1 else (132,167)]
        print("s =", s, "box in thousandths", box)
        for name, P in numerators(s).items():
            print(name, end=" ")
            lo, hi = bounds(P, box)
            if name == "h22" and lo <= 0:
                raise AssertionError("H22 sign")
            if name == "det" and lo <= Fraction(1,1000):
                raise AssertionError("Determinant lower bound")
            if name == "tr" and hi >= 100:
                raise AssertionError("Trace upper bound")
    print("PASS: h22 > 0, normalized determinant > 1/1000, normalized trace < 100.")


if __name__ == "__main__":
    main()
