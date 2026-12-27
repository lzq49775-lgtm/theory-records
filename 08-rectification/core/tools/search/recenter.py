"""Move an existing cubic certificate to a proposed smaller rational cap.

The shift is parallel to the identity in the temperature plane. We use
integer arithmetic and an exact check after rounding. This is a proposal,
not a guarantee that the shifted data satisfy the matrix conditions.
"""

from fractions import Fraction
from pathlib import Path
import argparse
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from verify import read, mesh, check_upper, require


def recenter(data, target):
    hot, cold = mesh(data)
    L = data["bands"][-1]
    degree = data["degree"]
    D = data["scale"]
    ctrl = data["controls"]
    U, V = ctrl[cold]
    F, G = ctrl[hot][0] - U, ctrl[hot][1] - V
    require(G >= F > 0 and target >= 1, "bad proposal")
    coeff = 10**16
    require(coeff % target.denominator == 0, "terminal denominator")
    # Displace by tau*(x,y-L) before normalizing. At the hot terminal
    # (G-L*tau)/(F+L*tau)=target. Position numerators are formed by
    # barycentric interpolation of the integer vertices, denominator d*D.
    tau = (G - target * F) / ((1 + target) * L)
    mul = coeff / (F + L * tau)
    delta = tau / Fraction(degree * D)
    pos = [(degree * x, degree * (y - L * D)) for x, y in data["points"]]
    tab = {((v, degree),): v for v in range(len(pos))}
    for a, b, c in data["faces"]:
        for i in range(degree + 1):
            for j in range(degree + 1 - i):
                key = tuple(sorted((v, w) for v, w in [(a, degree - i - j), (b, i), (c, j)] if w))
                if key not in tab:
                    tab[key] = len(pos)
                    pos.append(
                        (
                            sum(data["points"][v][0] * w for v, w in key),
                            sum((data["points"][v][1] - L * D) * w for v, w in key),
                        )
                    )
    require(len(pos) == len(ctrl), "wrong count")
    new = [
        [round((f - U + delta * x) * mul), round((g - V + delta * y) * mul)]
        for (x, y), (f, g) in zip(pos, ctrl)
    ]
    doc = {**data, "controls": new}
    cap, tests, slack = check_upper(doc)
    require(cap == target, "target changed")
    print(f"{cap} = {float(cap):.10f}, {tests} integer tests, smallest slack {slack}")
    return doc


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("target", type=Fraction)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    checked = recenter(read(args.input), args.target)
    if args.output:
        with args.output.open("x", encoding="utf-8") as f:
            json.dump(checked, f, separators=(",", ":"))
            f.write("\n")
