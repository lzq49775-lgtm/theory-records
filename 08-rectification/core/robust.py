"""Exact 1% stress test for the six-edge bridge, with C1 transitions.

All bounds use the same positive nominal multipliers as data/bridge.json.
A trial temperature is not a solved temperature. See the cut proof in the note.
"""

from fractions import Fraction as F
from verify import DATA, read, check_lower, require

EPS = F(1, 4)  # other half-width EPS / 4
ETA = F(1, 100)  # pointwise error on each conductivity
GEO = F(1, 100)  # multiplier error, e.g. area/length
U = tuple(map(F, ["0", "11.6675", "16.23436", "19.5012", "21"]))
V = tuple(map(F, ["21", "17.3634", "17.01624", "15.89684", "0"]))


def integrated_step(x, e):
    """Integral from -infinity to x of the cubic transition centred at zero."""
    if x <= -e:
        return F(0)
    if x >= e:
        return x
    z = x / e
    return e * (z / 2 + 3 * z * z / 8 - z**4 / 16 + F(3, 16))


def K(material, x):
    low = integrated_step(x - 16, EPS)
    high = integrated_step(x - 17, EPS / 4)
    return x + 63 * ({"A": F(0), "B": low - high, "C": low}[material])


def certificate():
    doc = read(DATA / "bridge.json")
    q, weights = check_lower(doc)
    require(q == F(2888623, 643129) and len(doc["nodes"]) == 5, "wrong nominal bridge")
    norm = doc["totals"][1]
    for m in "ABC":
        require(K(m, 0) == 0 and K(m, 21) == {"A": 21, "B": 84, "C": 336}[m], "mass")
    require(U[0] == V[-1] == 0 and U[-1] == V[0] == 21, "trials")
    # The following cut variable is one at node 4 and zero at node 0.
    # For experiment V it denotes the cold side. Currents R are signed
    # oppositely to the F currents on the same oriented bonds.
    rows = []
    for mask in range(8):
        bit = [0] + [(mask >> k) & 1 for k in range(3)] + [1]
        low, high = F(0), F(0)
        for w, (i, j, m, _, _) in zip(weights, doc["edges"]):
            val = (bit[j] - bit[i]) * w / norm
            f = val * (K(m, U[j]) - K(m, U[i]))
            r = val * (K(m, V[i]) - K(m, V[j]))
            low += min(f * (1 - ETA) * (1 - GEO), f * (1 + ETA) * (1 + GEO))
            high += max(r * (1 - ETA) * (1 - GEO), r * (1 + ETA) * (1 + GEO))
        rows.append((mask, low, high))
    Fmin = min(t[1] for t in rows)
    Rmax = max(t[2] for t in rows)
    require(Fmin > F(43897, 10000) and 0 < Rmax < F(10563, 10000), "cut bound")
    limit = 4 * (1 + ETA) / (1 - ETA)
    require(Fmin / Rmax > F(41559, 10000) > limit, "separation")
    return rows, Fmin, Rmax, limit


if __name__ == "__main__":
    data, f, r, limit = certificate()
    for i, a, b in data:
        print(f"mask {i:03b}   {float(a):.10f}   {float(b):.10f}")
    print("R_bridge >=", f / r, f"({float(f / r):.10f})")
    print("R_SP and R_pair <=", limit, f"({float(limit):.10f})")
