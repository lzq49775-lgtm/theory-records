"""Exact parameter calculations for the two local rounding guarantees."""
from fractions import Fraction as F
from decimal import Decimal, localcontext
from math import prod


def coefficients(h, two=True):
    if type(h) != int or h < 2:
        raise ValueError("H must be an integer >= 2")
    rho, k, beta = 1+F(1,h), h*h, F(1,h)
    d, r = 3*(h+6), 1+4*k
    j = d*d+1 if two else d
    A = r*(2+j**3)
    tau = F(1,12*A*h*h)
    q = F(125,121*d)-F(3,d*d) if two else F(1,d)-F(1,d*d)
    p = h*q
    p1 = p*(1-beta)
    xi = rho/(k*(rho-1))
    a = 2*(rho-1)+2*xi
    x = (rho-1)+(1+p1)*(1+rho)*xi+12*A*tau*rho/(rho-1)
    assert 0 < q < F(1, d-2) + F(1,d) and 0 < p1 < p < 1
    assert (1+(1 if two else 2)*rho)*p1 < 1
    c = (3-2*p1+(1-p1)*a+x)/(2-p1)
    return dict(H=h, K=k, rho=rho, beta=beta, tau=tau, r=r, A=A, D=d,
                q=q, p=p, net=p1, xi=xi, a=a, x=x, ratio=c)


def choose(epsilon, two=True):
    eps = F(epsilon)
    if eps <= 0:
        raise ValueError("positive epsilon required")
    target = (F(839,601) if two else F(7,5)) + eps
    h = 2
    while coefficients(h, two)["ratio"] >= target:
        h *= 2
    return coefficients(h, two)


def decimal(x, digits=24):
    with localcontext() as c:
        c.prec = digits
        return str(Decimal(x.numerator)/Decimal(x.denominator))


def main():
    for two in [False, True]:
        print("second choice" if two else "local minimum")
        for h in [256, 1024, 2048, 4096, 8192, 16384, 100000]:
            coeff = coefficients(h, two)
            print("H", h, "K", h*h, "p'", decimal(coeff["net"],10),
                  "ratio", coeff["ratio"], decimal(coeff["ratio"]))
        for k in range(1, 17):
            z = choose(F(1,10**k), two)
            assert z["ratio"] < (F(839,601) if two else F(7,5)) + F(1,10**k)
    exact = coefficients(8192, True)["ratio"]
    assert exact == F(3446660515951926473631, 2467774070728299642880)
    assert exact < F(1397,1000)
    # Verify the tangent identity after clearing 1331*(1+x)^2.
    for i in range(4):
        x = F(i,3)
        y = x*x/(1+x)**2
        assert (y-F(4,121)-F(324,1331)*(x-F(2,9)))*1331*(1+x)**2 == (9*x-2)**2*(7-4*x)
    for d in range(5,1500):
        assert F(2,9)-F(7,9*(d-1)) >= F(2,9)-F(1,d)
        base = F(1,d)*(1+F(4,121)-(1+F(324,1331))/d)
        assert base-F(1,2*d*d) > F(125,121*d)-F(3,d*d) > 0
    print("PASS. Exact tangent, thinning probability lower bound and 32 accuracy targets.")


if __name__ == "__main__":
    main()
