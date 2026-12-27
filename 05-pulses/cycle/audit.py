"""Exact checks independent of Swing, its result files and numerical solvers.

Run python -B -X utf8 audit.py. No optional packages. Decimal output is
for display only. Tests of examples do not substitute for the general proofs.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial, prod


def check(condition):
    if not condition:
        raise ArithmeticError("certificate mismatch")


def state(net, n):
    """Cold recurrence starting at 0, net entries (attenuation, q)."""
    x = [F(0)] * len(net)
    result = [F(0)]
    for k in range(n):
        x = [u * z + (1 - u) * q * int(k % 2 == 0)
             for (u, q), z in zip(net, x)]
        result.append(sum(x))
    return result


def report_pair(n, net_plus, net_minus, d, lam, verbose=False):
    """Check the two records using the physical recurrence, not moments."""
    W, observations = [], []
    for sign, net in zip((1, -1), (net_plus, net_minus)):
        check(all(F(0) < u < 1 and q > 0 for u, q in net))
        W.append(sum(q * (1-u) / (1+u) for u, q in net))
        observations.append([z - sign * (d + k*lam/2) + sign*d*(-1)**k
                             for k, z in enumerate(state(net, n))])
    check(observations[0] == observations[1])
    Wp, Wm = W
    risk = (Wp-Wm)/(Wp+Wm)
    check(Wp-Wm > 4*d and Wm > 0 and risk > 2*d/(Wm+2*d))
    if verbose:
        print("W+, W- =", Wp, Wm)
        print("common observations =", *observations[0])
        print("risk lower bound =", risk, f"({float(100*risk):.10f}%)")
        print("1 percent separation / K =", F(99,100)*Wp - F(101,100)*Wm)
    return Wm, risk


def two_modes():
    high = [(F(5,22), F(94864,3485)), (F(21,22), F(5808,41))]
    low = [(F(4,22), F(47432,1845)), (F(14,22), F(2057,205))]
    Wm, lower = report_pair(5, high, low, F(1,10), F(98,41), True)
    check(Wm >= 20 and lower > F(1,100))


def interpolation_check(m, case):
    """Construct every type of exact signed measure used in the proof."""
    r = 2*m
    d = F(1,10) if case in (1,3,4) else F(0)
    if case <= 3:
        nodes = [F(i,8*r) for i in range(1,r+1)]
    elif case == 4:
        nodes = [1-F(i,8*r) for i in range(r,0,-1)]
    else:
        odds = [F(2,factorial(r))] + [F(i) for i in range(2,r+1)]
        nodes = [x/(1+x) for x in odds]
    def P(z):
        return prod(z-u for u in nodes)
    A, B, C = map(P, (-1,0,1))
    if case in (1,2):
        n, lam, t = r-1, F(0), 20*B
    elif case == 3:
        n, t = r, 20*B
        lam = -(t*A + 4*d*B)/(C-B)
        check(0 < -lam <= 4*d)
    else:
        n = r+1
        if case == 4:
            lam = 4*d*B/(B-2*C)
        else:
            check(B == 2*C)
            lam = F(1)
        t = lam*C/A
        check(lam > 4*d)
    check(t > 0)
    plus, minus = [], []
    for u in nodes:
        def lag(z):
            return prod((z-y)/(u-y) for y in nodes if y != u)
        w = t*lag(-1) + (4*d-lam)*lag(0) + lam*lag(1)
        check(w != 0)
        (plus if w > 0 else minus).append((u, abs(w)*(1+u)/(1-u)))
    check(len(plus) == len(minus) == m)
    report_pair(n, plus, minus, d, lam)


def chebyshev(n):
    """T_n(1+2z) in increasing powers of z."""
    a, b = [1], [1,2]
    for _ in range(1,n):
        y = [0]*(len(b)+1)
        for i,s in enumerate(b):
            y[i] += 2*s
            y[i+1] += 4*s
        for i,s in enumerate(a):
            y[i] -= s
        a,b = b,y
    return b


def decompose(p):
    # p-b = (b-c) z^n + z(1+z) Q.
    n = len(p)-1
    b = p[0]
    c = sum(x*(-1)**i for i,x in enumerate(p))
    q = [0]
    for x in p[1:-1]:
        q.append(x-q[-1])
    check(min(q) >= 0 and b >= c and p[n] == b-c+q[-1])
    check(sum(p)-b == b-c+2*sum(q))
    return b-c, q[1:]


def noise():
    count = 0
    for n in range(1,13):
        p = chebyshev(n)
        a,q = decompose(p)
        for V,G in ((0,1),(1,0),(1,1),(1,2),(1,3),(3,1)):
            h = min(F(V,2), F(G,4))
            bound = 2*h*(sum(p)-p[0]) + (V-2*h)*a
            check(bound == V*a+min(G,2*V)*sum(q))
            # Construct a worst-case drift with alternating perturbation.
            increments = [V-2*h+2*h*(-1)**i for i in range(n)]
            check(max(map(abs,increments)) <= V)
            check(all(abs(x-y) <= G for x,y in zip(increments,increments[1:])))
            check(sum((-1)**i*x*y for i,(x,y) in enumerate(zip(p[1:],increments))) == bound)
            count += 1
    print("drift identities and attaining examples =", count)
    # Independent exhaustive integer search with nonclassical n=3 shapes.
    cases = 0
    for a,q0,q1 in product(range(4), repeat=3):
        p = [0,q0,q0+q1,q1+a]
        check(decompose(p) == (a,[q0,q1]))
        for V,G in product(range(3),range(6)):
            optimum = max(abs(p[1]*x-p[2]*y+p[3]*z)
                          for x,y,z in product(range(-V,V+1),repeat=3)
                          if abs(y-x) <= G and abs(z-y) <= G)
            check(optimum == a*V + (q0+q1)*min(2*V,G))
            cases += 1
    print("small integer drift optima =", cases)


def design():
    check(chebyshev(4) == [1,32,160,256,128])
    check(chebyshev(3) == [1,18,48,32])
    K = F(35,3)
    check(K/(98-2*K) == F(5,32))
    for n,expected in ((4,F(169,14569)),(5,F(1731,169831)),(6,F(197,19797))):
        C = sum(chebyshev(n))
        R = F(C+99,101*C-1)
        D = F(10*(C-100),99*(C-1))
        check(R == expected)
        print(f"n={n} C={C} no-slope risk={R} ({float(100*R):.10f}%)",
              f"delta_max for 1%={D} ({float(D):.13f} K)")
    # Remote sensor, signed step coefficients.
    u = F(99,100)
    net = [(u,F(1,2)),(u**3,F(-1,6))]
    gap = sum(q*(1-x)/(1+x) for x,q in net)
    value = sum(a*x for a,x in zip((-32,192,-416,384,-128),state(net,4)))/577
    check(gap == F(1,5910897) and value < 0)
    print("remote port signed gap and Q =",gap,value)


if __name__ == "__main__":
    design()
    noise()
    two_modes()
    for m,case in product(range(1,9),range(1,6)):
        interpolation_check(m,case)
    print("finite-mode interpolation pairs =", 8*5)
    print("OK")
