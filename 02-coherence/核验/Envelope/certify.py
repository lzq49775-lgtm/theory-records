"""Rational certificate for the worst uniform-ring / continuous-envelope ratio.

Run python -B certify.py. No floating-point computations or third-party modules.
"""
from fractions import Fraction as F
from math import factorial


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def floor_at(q, scale=10**50):
    return F((q * scale).__floor__(), scale)


def ceil_at(q, scale=10**50):
    return -floor_at(-q, scale)


def atan_inv(k):
    x = F(1, k)
    check(0 < x < 1, "atan series")
    a = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(40))
    return a, a + x**81 / 81


a, b = atan_inv(5)
c, d = atan_inv(239)
PI = floor_at(16*a - 4*d), ceil_at(16*b - 4*c)
check(3 < PI[0] < PI[1] < F(22, 7), "Machin bounds")


def ring(n):
    return PI[0] / n, PI[1] / n


def trig(x, odd):
    """Bounds at one rational x for sine (odd=1) or cosine (odd=0)."""
    check(0 < x < 1 and odd in (0, 1), "alternating trig series")
    p = sum((-1)**j * x**(2*j+odd) / factorial(2*j+odd) for j in range(22))
    return floor_at(p), ceil_at(p + x**(44+odd) / factorial(44+odd))


def atanh(x):
    """Horner evaluation rounded down, with explicit rounding and tail bounds."""
    check(0 < x <= F(4, 5), "atanh domain")
    z, acc, n = x*x, F(0), 260
    for j in reversed(range(n)):
        acc = floor_at(F(1, 2*j+1) + z*acc)
    error = (F(1, 10**50) + z**n / (2*n+1)) / (1-z)
    return x * acc, x * (acc + error)


def evaluate(rho, angle):
    """Enclose pi*phi and the log(tan h) derivative of log(phi)."""
    rl, rh = rho
    l, h = angle
    check(0 < rl <= rh and 0 < l <= h < 1, "positive box")
    sl, sh = trig(l, 1)[0], trig(h, 1)[1]
    cl, ch = trig(h, 0)[0], trig(l, 0)[1]
    check(0 < sl <= sh and 0 < cl <= ch, "trig box")
    xl, xh = floor_at(rl*sl/ch), ceil_at(rh*sh/cl)
    yl, yh = atanh(xl)[0], atanh(xh)[1]
    check(0 < xl <= xh < 1 and 0 < yl <= yh, "bias box")
    value = l*cl**2*xl/yh, h*ch**2*xh/yl
    low = cl**2 - sh**2 + sl*cl/h - xh/((1-xh**2)*yl)
    high = ch**2 - sl**2 + sh*ch/l - xl/((1-xl**2)*yh)
    return value, (low, high)


# Each row gives n and trial integers for 10^32 * (rho_cross, h_opt).
# certify() checks all enclosing endpoints independently.
ROWS = [
    (5, 74826185737111334504063066158248, 57628203536206204611384738103399),
    (6, 119211124044024871615675552341101, 48694360894973086728858125782342),
    (7, 153711659469358480857380034078905, 42149851558648994908096659049956),
    (8, 184778209753896062717965980216963, 37152468467030674806922800697356),
    (9, 214139055400573045470031306620502, 33213752282807880229259552670005),
    (10, 242497907481009588870164500321774, 30030331417671106909070423158010),
]


def bounds(box, places):
    scale = 10**places
    def fmt(x):
        i, j = divmod(int(x*scale), scale)
        return str(i) + "." + str(j).zfill(places)
    return "[" + fmt(floor_at(box[0], scale)) + ", " + fmt(ceil_at(box[1], scale)) + "]"


def certify(n, r, h):
    rho = F(r, 10**32), F(r+1, 10**32)
    # Allow for movement of the optimum over the whole rho box.
    opt = F(h-10, 10**32), F(h+11, 10**32)
    check(ring(n+1)[1] < opt[0] < opt[1] < ring(n)[0], (n, "interior peak"))
    for i, x in enumerate(rho):
        left = evaluate((x, x), ring(n))[0]
        right = evaluate((x, x), ring(n+1))[0]
        check(left[0] > right[1] if i == 0 else left[1] < right[0], (n, "crossing", i))
    for i, x in enumerate(opt):
        der = evaluate(rho, (x, x))[1]
        check(der[0] > 0 if i == 0 else der[1] < 0, (n, "peak", i))
    a, b = evaluate(rho, ring(n))[0]
    c, d = evaluate(rho, opt)[0]
    ratio = a/d, b/c
    check(0 < ratio[0] < ratio[1] < 1, (n, "ratio"))
    if n == 5:
        check(F("0.9892001159622545092802422188") < ratio[0]
              and ratio[1] < F("0.9892001159622545092802422189"), "worst ratio")
    else:
        check(ratio[0] > F(99, 100), (n, "second or later crossing"))
    print(f"{n}/{n+1}  rho = {bounds(rho, 32)}")
    print("      h_opt =", bounds(opt, 32))
    print("      R/U   =", bounds(ratio, 28))


def tail():
    check(sum(F(10, 9)**i / factorial(i) for i in range(5)) > 3, "log(3)")
    z = F(4, 7)
    delta = F(47, 1000)
    check(2*PI[1]/11 < z, "angle")
    check((F(1, 11)+F(1, 12)) / (4*(1-z*z/6)) < delta, "log mesh")
    x = F(21, 25)
    check(F(4, 5)/(1-delta) < x, "feasibility")
    check(F(4, 3)*z**2 + ((1+x*x)/(1-x*x))**2/4 < 9, "curvature")
    check(9*delta**2/2 == F(19881, 2000000) < F(1, 100), "tail loss")
    print("n >= 11: R/U > 1 - 19881/2000000 > 0.99")


if __name__ == "__main__":
    check([row[0] for row in ROWS] == list(range(5, 11)), "coverage")
    for row in ROWS:
        certify(*row)
    tail()
    print("PASS")
