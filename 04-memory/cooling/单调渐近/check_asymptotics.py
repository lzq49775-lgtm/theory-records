"""Five-variable stationary checks and an independent modal recomputation.

Run with python -B check_asymptotics.py (mpmath 1.3.0).
Optional --compare uses the parent directory's cooling.py.
The finite-P numbers are local stationary values, never global certificates.
"""
import math
from pathlib import Path
import sys
import mpmath as mp


def constants():
    r = mp.sqrt(2) - 1
    q0 = 1 - r
    K = 1 / (r * mp.sqrt(q0))
    c = -mp.log(r) + r * mp.log(2)
    d = c - mp.log(q0)
    tau0 = -r * (3*q0 - 1) / (2*mp.sqrt(q0))
    return r, q0, K, c, d, tau0


def check(level):
    mp.mp.dps = 64 + math.ceil(2*level / math.log(10))
    L, N = mp.mpf(level), mp.exp(level)
    P = N*N
    r, q0, K, c, d, tau0 = constants()
    log2 = mp.log(2)
    al, be = L + mp.log(q0)/2, L + mp.log(K) + r*log2
    delta = mp.findroot(lambda h: mp.exp(2*h)*(al-h)-(be+h), d/(2*L))
    R = K * mp.exp(delta)
    simple = 2*(al-delta)*R + R + K*K/R

    def modal(rate, q, w):
        def window(start, mass):
            h = rate * mass / P
            return mp.exp(-rate*start) * mass * (-mp.expm1(-h)/h)
        return window(0, q) + window(1-(1-q)/P, 1-q) - window(w, 1)

    def variables(a, z, u, v, tau):
        b, q = N*z, q0 + tau*L/N
        w, t = u/b, v/b
        A, B = -modal(a, q, w), modal(b, q, w)
        x, y = mp.exp(-a*t), mp.exp(-v)
        return a, b, q, w, t, A, B, x, y

    def loss(*params):
        *_, A, B, x, y = variables(*params)
        return N * (((1+x)/B + (1+y)/A)/(x-y) - 1/r**2)

    scales = (1, L, 1, 1, N/L**2)

    def scaled_gradient(*params):
        return tuple(scales[i]*mp.diff(
            loss, params, tuple(int(i == j) for j in range(5))) for i in range(5))

    def jacobian(*params):
        jac = mp.matrix(5, 5)
        for i in range(5):
            for j in range(i+1):
                order = tuple(int(i == k)+int(j == k) for k in range(5))
                value = mp.diff(loss, params, order)
                jac[i, j], jac[j, i] = scales[i]*value, scales[j]*value
        return jac

    guess = (al-delta, R*(al-delta), L+mp.log(R), L+mp.log(2*R), tau0)
    sol = tuple(mp.findroot(scaled_gradient, guess, J=jacobian,
                            tol=mp.mpf("1e-39"), maxsteps=40))
    a, z, u, v, tau = sol
    a, b, q, w, t, A, B, x, y = variables(*sol)
    p = B*(1+y) / (A*(1+x)+B*(1+y))
    assert 0 < a < b and 0 < q < 1 and 0 < p < 1
    assert q/P < w < 1-(2-q)/P and t > 0 and 0 < A < 1-q and 0 < B < q
    # Integrate the two trapezoids of the difference directly by their two
    # ramp lengths, instead of averaging over the three individual bath windows.
    def lobe(rate, mass, start, gap):
        return (mp.exp(-rate*start)*P/rate * mp.expm1(-rate*mass/P)
                * mp.expm1(-rate*(gap+mass/P)))

    def by_lobes(rate):
        return lobe(rate, q, 0, w-q/P) - lobe(rate, 1-q, w+q/P, 1-w-(2-q)/P)

    za, zb = by_lobes(a), by_lobes(b)
    first, second = p*za + (1-p)*zb, -p*za*x - (1-p)*zb*y
    assert min(first, second) > 0
    assert max(abs(za+A), abs(zb-B), abs(first-second),
               abs(N*(1/first - 1/r**2)-loss(*sol))) < mp.mpf("1e-46")
    # A second check of the optimal middle-window location and observation delay.
    def log_ratio(rate):
        return mp.log(mp.expm1(-rate/P)/mp.expm1(-rate*(1-1/P)))
    residual = max(max(map(abs, scaled_gradient(*sol))),
                   abs((b-a)*(w-q/P) - log_ratio(b) + log_ratio(a)),
                   abs((b-a)*t - mp.log((b/a)*(1+x)/(1+y))))
    assert residual < mp.mpf("1e-26")
    values = (a-L, z/K-L, u-L, v-u, tau, L*(loss(*sol)/K-2*L-2-c))
    err = (loss(*sol) - simple) * N/L**2
    return values, err, first


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    print("mpmath", mp.__version__)
    print("Local stationary checks. No finite-P global certificate.")
    print("N=exp(L), P=N^2, z=b/N, u=bw, v=bt, tau=N(q-q0)/L")
    print("Y=L*(N*(1/H-1/r^2)/K - 2L-2-c), E=N*(N*(1/H-1/r^2)-simple)/L^2")
    print(" L        a-L       z/K-L         u-L         v-u         tau"
          "           Y           E              H")
    for level in (4, 8, 16, 32, 64, 128, 256):
        vals, error, H = check(level)
        print(f"{level:3d}", *(f"{float(x):11.7f}" for x in (*vals, error)),
              mp.nstr(H, 13), flush=True)
        if "--compare" in sys.argv and level <= 32:
            sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
            from cooling import design
            r, q0, K, c, d, tau0 = constants()
            N, L = mp.exp(level), mp.mpf(level)
            a, b = L + vals[0], (L+vals[1])*K*N
            res = design(N*N, a, b, 38)
            expected = dict(q=q0+vals[4]*L/N, w=(L+vals[2])/b,
                            t=(L+vals[2]+vals[3])/b, margin=H)
            di = max(abs(mp.mpf(str(res[k])) - value) for k, value in expected.items())
            assert di < mp.mpf("1e-37")
            print("    cooling.py max abs difference in q, w, t, H:", mp.nstr(di, 9))
    r, q0, K, c, d, tau0 = constants()
    limits = (mp.log(q0)/2, c/2, mp.log(K), mp.log(2), tau0, -d*d/4)
    e_limit = (33 + 17*mp.sqrt(2))/24
    print("lim", *(f"{float(x):11.7f}" for x in (*limits, e_limit)), mp.nstr(r*r, 13))
    assert max(abs(x-y) for x, y in zip(vals, limits)) < mp.mpf(".01")
    assert abs(error-e_limit) < mp.mpf(".06")
    print("All positivity, timing, gradient and two-lobe checks passed.")
