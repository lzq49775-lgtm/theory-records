"""Independent floating-point check, mpmath >= 1.3.0, not a proof.

Use the two individual lobe integrals, delay t (not b*t), and numerical
derivatives of the full objective. No import from the interval proof.
"""
import mpmath as m

m.mp.dps = 65


def z(P, k, w):
    def lobe(q):
        d = min(q/2, 1/P)
        return (P/k)*m.expm1(-k*d)*m.expm1(-k*(q-d))
    return lobe(w) - m.exp(-k*w)*lobe(1-w)


def amplitude(P, a, b, w, t):
    A, B = -z(P, a, w), z(P, b, w)
    x, y = m.exp(-a*t), m.exp(-b*t)
    return (x-y)/((1+x)/B + (1+y)/A)


def solve(P, point):
    def val(*coords):
        return amplitude(P, *coords)

    def grad(*coords):
        return [m.diff(val, coords, tuple(int(i == j) for j in range(4)))
                for i in range(4)]
    sol = tuple(m.findroot(grad, point, tol=m.mpf("1e-56")))
    a, b, w, t = sol
    if not (0 < a < b and 0 < w < 1 and t > 0 and z(P,a,w) < 0 < z(P,b,w)):
        raise ArithmeticError("infeasible solution")
    residual = max(abs(x) for x in grad(*sol))
    if residual > m.mpf("1e-48"):
        raise ArithmeticError("stationarity residual")
    return sol, val(*sol)


if __name__ == "__main__":
    opt, M = solve(m.mpf(2), ("0.8", "15", "0.26", "0.25"))
    a, b, w, t = opt
    cutoff = 2/(1-w)
    for k,v in zip(("a","b","w","t","M(2)","P*"), (*opt, M, cutoff)):
        print(k, m.nstr(v,42))
    # Integrate the triangular waveform directly by numerical quadrature.
    def quad(k):
        f = lambda u: 2*k*m.exp(-k*u)*min(u, w-u) if u <= w else (
            -2*k*m.exp(-k*u)*min(u-w, 1-u))
        return m.quad(f, [0, w/2, w, (1+w)/2, 1])
    for k in (a,b):
        if abs(quad(k)-z(m.mpf(2),k,w)) > m.mpf("1e-52"):
            raise ArithmeticError("quadrature mismatch")
    print("P=2 quadrature residuals below 1e-52")
    print("dP   loss/dP^2              (w-w*)/eta")
    for j in (1, 3, 6, 9, 12, 15):
        dP = m.mpf(10)**(-j)
        P = cutoff+dP
        eta = 1-w-2/P
        sol, val = solve(P, opt)
        if not (sol[2] < 2/P < 1-sol[2]):
            raise ArithmeticError("wrong plateau")
        loss = (P*M/2-val)/(dP*dP)
        print(m.nstr(dP, 3), m.nstr(loss, 18), m.nstr((sol[2]-w)/eta, 18))
