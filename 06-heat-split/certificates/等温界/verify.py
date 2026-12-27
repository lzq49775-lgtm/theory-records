"""Fixed-grid interval certificate for c=sqrt(2), using Python integers only.

Run python -B verify.py after python -B hessian.py.
The three decimal guesses can be produced with locate.py.  No floating
arithmetic, solver output or saved run log is trusted by this verification.
"""
from math import factorial
from fractions import Fraction

Q = 10**155


def check(statement, reason):
    if not statement:
        raise AssertionError(reason)


def ceildiv(a, b):
    return -((-a)//b)


class I:
    """Closed rational intervals. lo and hi are integers in units of 1/Q."""
    def __init__(self, lo, hi):
        check(isinstance(lo, int) and isinstance(hi, int) and lo <= hi, "interval")
        self.lo = lo
        self.hi = hi

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, other):
        v = iv(other)
        return I(self.lo+v.lo, self.hi+v.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-iv(other))

    def __rsub__(self, other):
        return iv(other) + (-self)

    def __mul__(self, other):
        v = iv(other)
        p = [i*j for i in (self.lo, self.hi) for j in (v.lo, v.hi)]
        return I(min(p)//Q, ceildiv(max(p), Q))

    __rmul__ = __mul__

    def __truediv__(self, other):
        v = iv(other)
        check(v.lo*v.hi > 0, "zero in divisor")
        p = [(i*Q, j) for i in (self.lo, self.hi) for j in (v.lo, v.hi)]
        return I(min(i//j for i,j in p), max(ceildiv(i,j) for i,j in p))

    def __rtruediv__(self, other):
        return iv(other)/self

    def mag(self):
        return max(abs(self.lo), abs(self.hi))

    def __str__(self):
        # Each printed decimal endpoint is also rounded outwards.
        digits = 45
        unit = 10**digits
        def fmt(n):
            return ("-" if n < 0 else "")+str(abs(n)//unit)+"."+str(abs(n)%unit).zfill(digits)
        return "["+fmt(self.lo*unit//Q)+", "+fmt(ceildiv(self.hi*unit,Q))+"]"


def iv(x):
    if isinstance(x, I):
        return x
    if isinstance(x, int):
        return I(x*Q, x*Q)
    if isinstance(x, str):
        return iv(Fraction(x))
    if isinstance(x, Fraction):
        return iv(x.numerator)/x.denominator
    raise TypeError(type(x))


def exp(x):
    check(x.mag() <= Q, "exp domain")
    n = 120
    p = iv(1)
    for i in range(n, 0, -1):
        p = 1 + x*p/i
    tail = ceildiv(3*Q, factorial(n+1))
    return p + I(-tail, tail)


def log_sqrt_two():
    # atanh(1/3). Bound the remaining positive series geometrically.
    n = 180
    p = sum(iv(1)/((2*i+1)*3**(2*i+1)) for i in range(n))
    return p+I(0,ceildiv(9*Q, 8*(2*n+1)*3**(2*n+1)))


d = log_sqrt_two()


def L(z):
    return z/(1-exp(-z))


def Lp(z):
    e = exp(-z)
    return (1-(1+z)*e)/((1-e)*(1-e))


def branch_term(s, l, x):
    t = L(s*d)*x
    z = s*(t-d)
    a = (L(z)-L(-s*d))/(s*t)
    b = Lp(z)
    D = 1+l+s*l*x*a
    p = s*a*(1+l)*(1+s*l*x)/D
    px = p*((b-a)/a + s*l*x/(1+s*l*x)-s*l*x*b/D)
    pu = p*(l/(1+l)+s*l*x/(1+s*l*x)-(l+s*l*x*a)/D)
    return p, px, pu


def model(l, x, y):
    p, px, pu = branch_term(1,l,x)
    q, qy, qu = branch_term(-1,l,y)
    g = -l/(1+l)*x*y/(x+y)*(p+q)
    grad = (1/(1+l)+(pu+qu)/(p+q), y/(x+y)+px/(p+q), x/(x+y)+qy/(p+q))
    return g, grad


def independent(s, l, x, w0, r):
    K = w0*L(s*d)/l
    v = 1/(1/w0+s*d/K)
    w = w0/(1+s*l*x)
    check(min(K.lo,v.lo,w.lo,w0.lo)>0,"positive finite equipment")
    print("donor" if s == 1 else "receiver")
    for label, value in [("w0",w0),("K",K),("v",v),("w",w),("w/w0",w/w0)]:
        print(label,value)

    def direct(u):
        z = K*(1/u-1/v)
        h = exp(z)
        F = (h-1)/(h/u-1/v)
        check(F.lo>0 and (u-F).lo>0 and (v-F).lo>0,"positive differences")
        return z,F,(F/u)*(F/u)*Lp(z)

    z0,F0,m0 = direct(w0)
    z,F,m = direct(w)
    check((F0/w0-r).mag() < Q//10**75 and (z0+s*d).mag() < Q//10**75, "nominal")
    check(z.mag() < d.lo, "adjusted band")
    print("z adjusted",z)
    print("Q adjusted",F)
    print("marginal before",m0)
    print("marginal after",m)
    return w,F,m


def main():
    centers = [
        "0.4076590501211847830986070569814743199712939307139623808990168839636539848491754177719818104697846021867031228276459",
        "0.1319973388613827464012418756057858263320280837409935140040037255722146683002915605772691337769983266195242466617136",
        "0.1351884371854683855138301352012859595559620887631810989662834121674192653186621795473494228232273198400649406821068",
    ]
    guesses = list(map(iv, centers))
    g0, grad = model(*guesses)
    check(g0.lo>Q//1000, "candidate superlevel")
    check(sum(t.mag() for t in grad) < Q//10**100, "log gradient")
    print("PASS: gain > 0.001, log-gradient 1-norm < 1e-100 at the decimal center.")
    # The integer Hessian certificate implies -Hess(log G) >= 1e-13 I on
    # this superlevel. The distance in log variables is then < 1e-87.
    # Exponentiation has Lipschitz constant <= 1 here.
    rbox = Q//10**80
    l,x,y = [t+I(-rbox,rbox) for t in guesses]
    check(l.lo>0 and l.hi<Q and x.lo>0 and y.lo>0, "box")
    check((2*d-L(d)*x).lo>0 and (2*d-L(-d)*y).lo>0, "interior adjustments")
    g, residual = model(l,x,y)
    for t in residual:
        check(t.lo<=0<=t.hi, "stationarity interval")
    r = 1/(1+l)
    for label,value in [("d",d),("lambda",l),("x",x),("y",y),("r",r),("G",g),("100 G",100*g),("G/(1+G)",g/(1+g))]:
        print(label,value)
    w0 = y*(1+l*x)/(x+y)
    wD,QD,mD = independent(1,l,x,w0,r)
    wR,QR,mR = independent(-1,l,y,1-w0,r)
    g2 = (QD+QR)/r-1
    for t in (g2-g,wD+wR-1,mD-mR):
        check(t.lo<=0<=t.hi and t.mag()<Q//10**75, "physical cross-check")
    print("G direct",g2)
    print("PASS: total flow, target heat and equal marginals agree within 1e-75.")


if __name__ == "__main__":
    main()
