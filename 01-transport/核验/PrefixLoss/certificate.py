"""Rational verification of every numerical bound in the accompanying note."""
from fractions import Fraction as Q
from math import lcm


def verify():
    logs = {}
    for q, m, lower in [(6, 23, 179175946), (7, 27, 194591014), (8, 34, 207944154)]:
        y = Q(q - 1, q + 1)
        partial = 2 * sum(y ** (2*j + 1) / (2*j + 1) for j in range(m+1))
        logs[q] = Q(lower, 10**8)
        assert partial > logs[q]
        print("ln", q, ">", logs[q], "verified through", m)

    for q, r, a, b, h in [(7, 7, 66, 131, 104326), (6, 6, 0, 1, 106256),
                         (8, 6, 5, 13, 106430)]:
        T = a*logs[q] + b*(1 - Q(1, r*(r-1)))*logs[r]
        p = a + Q(b, r)
        u = 2*a*q + b*(2*r + 1)
        v = a*q + b*(2*r + 1)
        scale = lcm(T.denominator, p.denominator)
        assert T > p > 0 and v > 0
        assert (T-p)/max(u-p, T+v) > Q(h, 10**6)
        T, p, u, v = [int(x*scale) for x in (T, p, u, v)]
        left = 10**6*(T-p) - h*(u-p)
        right = 10**6*(T-p) - h*(T+v)
        assert min(left, right) > 0
        print(f"A({q})*{a} + B({r})*{b}  h={h}  scale={scale}")
        print("T,p,u,v", T, p, u, v, "margins", left, right)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    verify()
