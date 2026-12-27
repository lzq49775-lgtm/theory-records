"""Rational comparisons used in (S1) through (S5). No input files required."""
from fractions import Fraction as F


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)
    print("PASS", label)


def main():
    pi_upper = F(22, 7)
    delta = F("0.02")
    sqrt_delta_upper = F("0.14143")
    q = F("0.30")
    sine = F("0.681")
    w_coarse = F("1.91")
    w = F("1.043")
    require(sqrt_delta_upper**2 > delta, "sqrt(delta) < .14143")
    require(1 - 2*pi_upper*sqrt_delta_upper/(1-delta) > q*q,
            "minimum radius / maximum radius > .30")
    require((1-q)/(1+q)+sqrt_delta_upper < sine, "sine bound < .681")
    require((1-delta)*(1-sine*sine)*w_coarse > 1, "w < 1.91")
    for u in [w, w_coarse]:
        require((u-1)*(2-u)/2 > delta/(1-delta), "Fourier exclusion at "+str(u))
    coefficient = (1-delta)*(2-w)/2
    require(coefficient == F("0.46893"), "Fourier slope >= .46893")
    # Strict lower bound for the radial mean and upper bound for its oscillation.
    lower = F("0.9788")
    upper = F("0.268")
    require(1-(1+w*w)*delta > lower**2, "normalized mean > .9788")
    require((pi_upper*w)**2*delta/3 < upper**2, "normalized oscillation < .268")
    require(lower-upper > F(".71") and F(".71")**2 > F(".50"),
            "minimum square > .50/n")
    require(F(".50")/w > F(".479"), "minimum square > .479 h/pi")
    z_upper = w*pi_upper/3
    require(1-z_upper**2/6 > 1/F("1.26"), "2h/sin(2h) < 1.26 at long endpoint")
    require(F(".35")*F("1.26") == F(".441") < coefficient, "strict endpoint separation")


if __name__ == "__main__":
    main()
