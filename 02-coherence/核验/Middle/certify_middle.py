"""Rational middle-range check. Run python -B certify_middle.py > middle.csv."""
import sys
from fractions import Fraction as F
from functools import lru_cache
from math import ceil
from pathlib import Path
from runpy import run_path

helpers = run_path(str(Path(__file__).resolve().parents[1] / "Envelope" / "certify.py"))
check, ring, trig, floor_at, ceil_at = (helpers[key] for key in
                                       ("check", "ring", "trig", "floor_at", "ceil_at"))


S, N = 10**32, 224
terms = [(S//d, -(-S//d)) for d in range(2*N-1, 0, -2)]
check(F(7, 10)**N / ((2*N+1)*F(3, 10)) < F(1, S), "g tail")


def g_box(xl, xh):
    """Interval for atanh(x)/x over xl..xh, using scaled integer Horner."""
    check(0 <= xl <= xh and xh*xh <= F(7, 10), "g domain")
    zl, zh = int(S*xl*xl), ceil(S*xh*xh)
    a = b = 0
    for low, high in terms:
        a = low + zl*a//S
        b = high - (-zh*b//S)
    return F(a, S), F(b+1, S)


def log_upper(q):
    check(q > 0, "log domain")
    t = (q-1)/(q+1)
    lo, hi = g_box(abs(t), abs(t))
    return 2*t*(lo if t < 0 else hi)


@lru_cache(None)
def geometry(j):
    l, h = ring(j)
    sl, sh = trig(l, 1)[0], trig(h, 1)[1]
    cl, ch = trig(h, 0)[0], trig(l, 0)[1]
    check(0 < sl <= sh and 0 < cl <= ch, (j, "trig"))
    cs = floor_at(cl**2, S), ceil_at(ch**2, S)
    tan = floor_at(sl/ch, S), ceil_at(sh/cl, S)
    B = floor_at(cl**2-sh**2+sl*cl/h, S), ceil_at(ch**2-sl**2+sh*ch/l, S)
    return cs, tan, B


def data(j, rho):
    (cl, ch), (tl, th), _ = geometry(j)
    xl, xh = rho[0]*tl, rho[1]*th
    gl, gh = g_box(xl, xh)
    value = cl/(j*gh), ch/(j*gl)
    m = 1/((1-xl*xl)*gh), 1/((1-xh*xh)*gl)
    beta = j*rho[0]**2/(ch*(1-xl*xl)), j*rho[1]**2/(cl*(1-xh*xh))
    return value, m, beta


def crossing(k):
    def sign(r):
        a, b = data(k, (r, r))[0]
        c, d = data(k+1, (r, r))[0]
        check(a > d or b < c, (k, "undecided crossing sign"))
        return a > d
    l, h = F(3*k, 13), F(13*k, 50)
    check(sign(l) and not sign(h), (k, "bracket"))
    for _ in range(52):
        t = (l+h)/2
        if sign(t):
            l = t
        else:
            h = t
    check(sign(l) and not sign(h) and h-l < F(1, 10**15), (k, "crossing"))
    return l, h


def loss_upper(k, b, c):
    """Upper bound on k^2 (1 - (max F)^(-2)) for the worst corner."""
    r0 = c*(1+b)/(b*(1+c))
    L = 2*(c*log_upper(r0) + log_upper((1+b)/(1+c)))
    check(0 < L < F(1, 50), (k, "log loss"))
    return k*k*(L-L**2/2+L**3/6)


def branch(k, j, rho):
    _, (ml, mh), beta = data(j, rho)
    Bl, Bh = geometry(j)[2]
    bl, bh = (ml-1)/2, (mh-1)/2
    cl, ch = (Bl-1)/2, (Bh-1)/2
    check(0 < bl <= bh and 0 < cl <= ch, (k, j, "positive b,c"))
    if j == k:
        check(bl > ch and F("2.0199") < ml <= mh < F("2.05646"), (k, j, "m"))
        b, c = bh, cl
        r = max(F("0.76764"), 1-F("3.232")/k)
        bound = F("2.017")
    else:
        check(j == k+1 and bh < cl and F(5, 3) < F("1.72255") < ml <= mh < F("1.97297"),
              (k, j, "m"))
        check(Bh-ml < min(F("0.145182"), F("2.417")/k), (k, j, "B-m"))
        b, c = bl, ch
        r = min(F("1.28709"), 1+F("3.733")/k)
        bound = F("1.996")
    d = loss_upper(k, b, c)
    check(d < bound, (k, j, "loss"))
    check(c*log_upper(r) + log_upper(1+b-b*r) < 0, (k, j, "r test"))
    return (ml, mh), beta, d, Bh-ml


def decimal(q, digits=12, upper=False):
    s = 10**digits
    x = ceil_at(q, s) if upper else floor_at(q, s)
    a, b = divmod(int(abs(x)*s), s)
    return ("-" if x < 0 else "") + str(a) + "." + str(b).zfill(digits)


def interval(t, digits=12):
    return [decimal(t[0], digits), decimal(t[1], digits, True)]


def main():
    print("k,rho_lo,rho_hi,m_k_lo,m_k_hi,m_next_lo,m_next_hi,"
          "beta_ratio_lo,k2loss_k_hi,k2loss_next_hi,B_next_minus_m_next_hi")
    for k in range(13, 100):
        rho = crossing(k)
        m, beta, d, _ = branch(k, k, rho)
        m1, beta1, d1, gap = branch(k, k+1, rho)
        ratio = beta[0]/beta1[1]
        check(ratio > F("1.025"), (k, "beta order"))
        print(",".join([str(k), *interval(rho, 15), *interval(m), *interval(m1),
                        decimal(ratio), decimal(d, upper=True), decimal(d1, upper=True),
                        decimal(gap, upper=True)]))
    print("PASS: 87 crossings and 174 branches", file=sys.stderr)


if __name__ == "__main__":
    main()
