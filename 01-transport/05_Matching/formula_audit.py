"""Focused layout regression check. Requires the sibling HeatSplit sources and Typst."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/"06-heat-split"/"certificates"))
from formula_check import PRODUCTS, check, formulas, walk, pretty

file="../../01-transport/05_Matching/transport.typ"
PRODUCTS[file]=["J_<0>(W_<t> (k)−T_<t> (k))/(V)", "U_<i>(ρ)/(ρ−1)"]
if __name__=="__main__":
    total=check(file,["s_<i(t)>"]*2)
    rows=[pretty(e) for e in formulas(file)]
    assert any("∑_<i> (f_<i>−f_<i+1>)" in s for s in rows)
    assert any("d'_<ν>" in s and "o_<ℓ> (ν)" in s for s in rows)
    assert any("W_<t> (k))/(M)" in s for s in rows)
    assert any("F_<λ> (b)" in s for s in rows)
    assert not any("d_<k'>" in s for s in rows)
    print("PASS summation scope, prime placement, capacity test and prefix arguments")
