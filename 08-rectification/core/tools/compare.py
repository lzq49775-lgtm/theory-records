"""Rebuild the intermediate candidates and certify that both endpoints improved.

The 'comparison' directory contains earlier designs from this project.
The preprint bounds are recorded as fractions, independently of these designs.
"""

import csv
from fractions import Fraction as Q
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from rebuild import from_points
from tools.search.recenter import recenter
from verify import DATA, read, require, check_lower, check_upper

OLD = ROOT / "comparison"


def previous(tag):
    pairs = {}
    with (OLD / (tag + "_design.csv")).open(encoding="utf-8", newline="") as inp:
        for row in csv.DictReader(inp):
            j, i, x, s = map(int, row.values())
            require((j, i) not in pairs, "duplicate old coordinate")
            pairs[j, i] = Q(x, 10**5), Q(s, 10**5)
    return from_points(tag, pairs)


def compare(tag, S, prior, lo, up, old_cap):
    prev = previous(tag)
    witness = read(DATA / (tag + "_ladder.json"))
    old = read(OLD / (tag + "_upper.json"))
    rerun = read(OLD / (tag + "_rerun.json"))
    current = read(DATA / (tag + "_upper.json"))
    require(all(d["bands"] == witness["bands"] for d in (old, rerun, current, prev)), "wrong benchmark")
    old_value = check_lower(prev)[0]
    lower = check_lower(witness)[0]
    a = check_upper(old)[0]
    b = check_upper(rerun)[0]
    c = check_upper(current)[0]
    require(a == b == old_cap and c == up, "cap mismatch")
    require(S < old_value < lo < lower < up < old_cap < prior, "improvement")
    require(recenter(rerun, up) == current, "recentered control mismatch")
    print(f"{tag} exact ordering verified, displaying rounded witnesses")
    print(f"  lower witness {float(old_value):.14f} -> {float(lower):.14f}")
    print(f"  internal upper {old_cap} -> {up}")
    print(f"  reduction from Lv, Appendix C ({prior}) = {float(100 * (1 - up / prior)):.9f}%")
    print(f"  reported width / lower threshold = {float(100 * (up / lo - 1)):.9f}%")
    print(f"  improvement of lower threshold over S = {float(100 * (lo / S - 1)):.9f}%")


if __name__ == "__main__":
    compare("critical", 4, Q(8093408603, 1246125000), Q("4.5061974"), Q("4.512316"), Q("4.51234"))
    compare(
        "equal", Q(43, 22), Q(22903144597, 9999990000), Q("1.9608977"), Q("1.9612224"), Q("1.96123")
    )
    print("PASS both rational improvements and both control arrays reproduced")
