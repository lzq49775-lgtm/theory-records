"""Constructive routines, rod budgets, limiting families and corruption tests."""

import random
import unittest
from fractions import Fraction as Q
from pathlib import Path

import budget
import cascade
import curve
import integrals
import series
import short

EXAMPLES = Path(__file__).resolve().parent / "examples"


class SeriesTests(unittest.TestCase):
    def test_published_cases(self):
        for name, ref in (("critical", 4), ("equal", Q(43, 22)), ("two-laws", 3), ("six-bands", 2)):
            doc = series.load(EXAMPLES / (name + ".json"))
            sol = series.solve(doc)
            self.assertEqual(series.certify(doc, sol), ref)

    def test_two_bands(self):
        gen = random.Random(1521)
        for _ in range(100):
            a, b, m, n, p, q, r, s = [gen.randrange(1, 500) for _ in range(8)]
            doc = {"widths": [a, b], "laws": {"X": [m, n], "Y": [p, q], "Z": [r, s]}}
            d = [Q(n, m), Q(q, p), Q(s, r)]
            y = b * min(d)
            D = max(d) / min(d)
            opt = min((a + D * y) / (a + y), D * (a + y) / (a + D * y))
            sol = series.solve(doc)
            self.assertEqual(series.certify(doc, sol), opt)
            self.assertEqual(Q(sol["network_upper"]), opt)

    def test_random_tables(self):
        gen = random.Random(78241)

        def draw():
            return str(Q(gen.randint(1, 130), gen.randint(1, 41)))

        for m in range(1, 11):
            for k in range(1, 7):
                for _ in range(5):
                    doc = {
                        "widths": [draw() for _ in range(m)],
                        "laws": {str(i): [draw() for _ in range(m)] for i in range(k)},
                    }
                    sol = series.solve(doc)
                    result = series.certify(doc, sol)
                    self.assertLessEqual(len(sol["rods"]), max(1, 2 * m - 2))
                    self.assertGreaterEqual(result, 1)
                    if k == 1:
                        self.assertEqual(result, 1)
                    # Arbitrary scaling of rows and common scaling of temperatures.
                    changed = {
                        "widths": [str(Q(a) * 7 / 13) for a in doc["widths"]],
                        "laws": {
                            z: [str((int(z) + 1) * Q(v)) for v in row] for z, row in doc["laws"].items()
                        },
                    }
                    rev = {
                        "widths": doc["widths"][::-1],
                        "laws": {z: row[::-1] for z, row in doc["laws"].items()},
                    }
                    self.assertEqual(series.solve(changed)["S"], sol["S"])
                    self.assertEqual(series.solve(rev)["S"], sol["S"])

    def test_minimum_rod_count(self):
        for n in [1, 2, 3, 5, 10, 15, 20]:
            for R, c in [(Q(8, 3), Q(3, 2)), (Q(10001, 10000), Q(1001, 1000)), (Q(5), Q(11, 10))]:
                A = R * c
                widths = [str(n * (R * c * c - 1))] + [str(c * (R - 1))] * n
                laws = {
                    str(i): [1] + [str(A if j % 2 == i else 1 / A) for j in range(1, n + 1)]
                    for i in range(2)
                }
                result = series.solve({"widths": widths, "laws": laws})
                self.assertEqual(Q(result["S"]), R)
                self.assertEqual(len(result["rods"]), 2 * n)
                _, _, summary = budget.experiment(n, R, c)
                self.assertLess(Q(summary["short_upper"]), R)
                if n == 3 and R == Q(8, 3):
                    self.assertEqual(Q(summary["short_upper"]), Q(128, 53))
                    self.assertEqual(Q(summary["relative_loss_at_least"]), Q(5, 53))

    def test_budget_curve(self):
        for n in (1, 2, 3, 5, 10, 20):
            for k in range(1, n + 1):
                table, chain, stats = budget.experiment(n, Q(5, 2), 2, k)
                self.assertEqual(table["widths"], [str(3 * n)] + [1] * n)
                self.assertEqual(Q(stats["short_upper"]), Q(10 * n, 4 * n + k))
                self.assertEqual(Q(stats["relative_loss_at_least"]), Q(k, 4 * n + k))
                self.assertEqual(len(chain["rods"]), 2 * n)
                if k == n:
                    self.assertEqual(stats["short_upper"], "2")
                if 19 * (2 * n - k) < 34 * n:
                    self.assertLess(Q(stats["short_upper"]), Q(19, 8))

    def test_budget_outside_range(self):
        for k in (0, -1, 6, 7, True):
            with self.assertRaises(ValueError):
                budget.experiment(3, 2, 2, k)

    def test_general_family(self):
        for h in [Q(1001, 1000), Q(3, 2), Q(5), Q(123456789)]:
            d = {
                "widths": [str(h * h), 1, str(h)],
                "laws": {"A": [1] * 3, "B": [1, str(h**3), 1], "C": [1] + [str(h**3)] * 2},
            }
            sol = series.solve(d)
            self.assertEqual(series.certify(d, sol), h)
            self.assertEqual(Q(sol["network_upper"]), 2 * h)

    def test_bad_laws(self):
        for doc in [
            {"widths": [1, -1], "laws": {"A": [1, 2]}},
            {"widths": [1], "laws": {"X": [3, 4]}},
            {"widths": [1], "laws": {"X": [0]}},
            {"widths": [1], "laws": {}},
            {"widths": [1], "laws": {"B": [True]}},
        ]:
            with self.assertRaises(ValueError):
                series.solve(doc)

    def test_corrupt_witness(self):
        doc = series.load(EXAMPLES / "critical.json")
        for change, reason in [
            (lambda d: d.update(S="3"), "comparison"),
            (lambda d: d["rods"][0].__setitem__(3, "1/15"), "incorrect rod"),
            (lambda d: d["points"].pop(1), "unsplit breakpoint"),
            (lambda d: d["strips"][0].__setitem__(2, 1), "strip identity"),
            (lambda d: d.update(network_upper="7"), "strip bound"),
            (lambda d: d["rods"].pop(), "incomplete partition"),
        ]:
            sol = series.solve(doc)
            change(sol)
            with self.assertRaisesRegex(ValueError, reason):
                series.certify(doc, sol)


class StaircaseTests(unittest.TestCase):
    def test_every_step(self):
        for n in [*range(1, 11), 20]:
            for k in range(0, n + 1, 2):
                p = 2 * n - k
                even = short.for_budget(n, p)
                odd = short.for_budget(n, p + 1)
                value = Q(5, 2) - Q(3 * k, 4 * n)
                self.assertEqual(even, short.build(n, k))
                self.assertEqual(short.check(even), value)
                self.assertEqual(short.check(odd), value)
                for name in ("states", "materials_and_weights", "rods", "SP"):
                    self.assertEqual(even[name], odd[name])
                for doc in (even, odd):
                    missing = 2 * n - doc["budget"]
                    cap = (
                        budget.experiment(n, Q(5, 2), 2, missing)[2]["short_upper"]
                        if missing > 0
                        else "5/2"
                    )
                    self.assertEqual(doc["global_cap"], cap)
                if k == n:
                    self.assertEqual(value, Q(7, 4))
                    self.assertEqual(even["global_cap"], "2")

    def test_five_bands(self):
        for p, t, cap in [
            (4, "7/4", "2"),
            (5, "7/4", "40/19"),
            (6, "17/8", "20/9"),
            (7, "17/8", "40/17"),
            (8, "5/2", "5/2"),
        ]:
            data = short.for_budget(4, p)
            self.assertEqual((data["SP"], data["global_cap"]), (t, cap))

    def test_reject(self):
        for p in [0, -1, 5, 14, False, "8"]:
            with self.assertRaises(ValueError):
                short.for_budget(5, p)
        for change, reason in [
            (lambda d: d.update(budget=7), "budget"),
            (lambda d: d.update(missing=3), "parameters"),
            (lambda d: d.update(SP="99/40"), "formula"),
            (lambda d: d.update(global_cap="2"), "formula"),
            (lambda d: d["materials_and_weights"][0].__setitem__(1, "9/10"), "currents"),
            (lambda d: d["states"][1].__setitem__(0, "-1"), "order"),
            (lambda d: d["states"].pop(), "size"),
        ]:
            doc = short.for_budget(4, 5)
            change(doc)
            with self.assertRaisesRegex(ValueError, reason):
                short.check(doc)


class AllGraphTests(unittest.TestCase):
    def test_every_label_count(self):
        for n in [*range(1, 21), 31, 32, 55]:
            previous = Q(1)
            for p in [*range(1, 2 * n + 3), 10**12]:
                doc = curve.build(n, p)
                t = curve.check(doc)
                self.assertGreaterEqual(t, previous)
                self.assertLessEqual(t, Q(4, 3))
                self.assertEqual(t == Q(4, 3), p >= 2 * n)
                self.assertEqual(t == 1, p == 1)
                if n % 2 == 0 and p == n:
                    self.assertEqual(t, Q(7, 6))
                    self.assertEqual(doc["relative_loss"], "1/8")
                previous = t

    def test_exact_values(self):
        self.assertEqual(
            [curve.optimum(4, p) for p in range(1, 9)],
            [1, Q(14, 13), Q(14, 13), Q(7, 6), Q(7, 6), Q(5, 4), Q(5, 4), Q(4, 3)],
        )
        self.assertEqual(curve.optimum(5, 2), Q(18, 17))
        self.assertEqual(curve.optimum(5, 3), Q(17, 16))

    def test_band_by_band_integration(self):
        for n in [1, 2, 3, 4, 7, 8, 13]:
            doc = curve.table(n)
            breaks, materials = series.parse(doc)
            unlimited = series.solve(doc)
            self.assertEqual(Q(unlimited["S"]), Q(4, 3))
            self.assertEqual(len(unlimited["rods"]), 2 * n)
            for p in range(1, 2 * n + 2):
                design = curve.build(n, p)
                for x, y in design["states"]:
                    for v in (Q(x), Q(y)):
                        for label, values in materials.items():
                            exact = sum(
                                w * max(0, min(v, b) - a) for w, a, b in zip(values, breaks, breaks[1:])
                            )
                            self.assertEqual(curve.primitive(n, label, v), exact)

    def test_smooth_values_and_designs(self):
        for n in [1, 2, 3, 4, 5, 6, 9, 12, 19, 36]:
            for p in range(1, 2 * n + 3):
                step = curve.build(n, p)
                smooth = curve.build(n, p, True)
                self.assertEqual(curve.check(step), curve.check(smooth))
                self.assertEqual(step["materials_and_weights"], smooth["materials_and_weights"])
                for (x, y), (X, Y) in zip(step["states"], smooth["states"]):
                    for a, b in [(Q(x), Q(X)), (Q(y), Q(Y))]:
                        for label in ("U", "V"):
                            self.assertEqual(
                                curve.primitive(n, label, a), curve.smooth_primitive(n, label, b)
                            )
        doc = curve.build(5, 4, True)
        doc["law"] = "step"
        with self.assertRaisesRegex(ValueError, "terminal"):
            curve.check(doc)

    def test_smooth_interior(self):
        # Integrate the two laws independently using exact Boole weights.
        # The conductivity is quartic on each outer band.
        n = 8
        for m in ["U", "V"]:
            a = 23 * n
            for i in range(n):
                high = (i % 2 == 1) == (m == "U")
                for t in [Q(0), Q(1, 13), Q(2, 9), Q(1, 2), Q(7, 10), Q(1)]:

                    def f(x, high=high):
                        return 1 + 240 * x**2 * (1 - x) ** 2 if high else 1

                    val = sum(c * f(t * j / 4) for j, c in enumerate([7, 32, 12, 32, 7])) * t / 90
                    b = curve.smooth_primitive(n, m, Q(a + i))
                    self.assertEqual(curve.smooth_primitive(n, m, a + i + t), b + val)
                    self.assertTrue(1 <= f(t) <= 16)

    def test_bad_budgets(self):
        for n, p in [(False, 3), (3, True), (-1, 3), (3, -2), (3, 0), (0, 0), (1.2, 2)]:
            with self.assertRaises(ValueError):
                curve.build(n, p)

    def test_bad_witness(self):
        for amend, reason in [
            (lambda d: d.update(ratio="11/10"), "formula"),
            (lambda d: d.update(relative_loss="0"), "loss"),
            (lambda d: d.update(budget=3), "formula"),
            (lambda d: d.update(rods=2), "budget"),
            (lambda d: d["states"][0].reverse(), "terminal"),
            (lambda d: d["materials_and_weights"][0].__setitem__(0, "U"), "currents"),
            (lambda d: d["materials_and_weights"][1].__setitem__(1, "-1"), "geometry"),
            (lambda d: d["states"][2].__setitem__(0, True), "quoted"),
        ]:
            doc = curve.build(4, 5)
            amend(doc)
            with self.assertRaisesRegex(ValueError, reason):
                curve.check(doc)


class IntegralProfileTests(unittest.TestCase):
    fixture = EXAMPLES.parent / "profiles" / "linear.json"

    def test_linear_knots_and_witnesses(self):
        medium = integrals.Profile(series.load(self.fixture))
        self.assertEqual((medium.k0, medium.A, medium.low, medium.D), (2, 48, 4, 4))
        self.assertEqual(medium.cut, [24, 25, 27, 30])
        self.assertEqual(medium.K("X", Q(97, 4)), Q(195, 4))
        self.assertEqual(medium.K("Y", Q(97, 4)), Q(197, 4))
        self.assertEqual(medium.K("X", 30), 64)
        self.assertEqual(medium.K("Y", 30), 68)
        values = [1, Q(17, 16), Q(16, 15), Q(17, 15), Q(17, 15), Q(6, 5), Q(6, 5)]
        for p, target in enumerate(values, 1):
            self.assertEqual(medium.check(medium.build(p)), target)
        self.assertEqual(
            medium.build(3)["materials_and_weights"], [["X", "1/4"], ["Y", "1/4"], ["X", "1/52"]]
        )

    def test_independent_step_curves(self):
        for n in range(1, 10):
            medium = integrals.Profile(curve.table(n))
            for p in range(1, 2 * n + 4):
                got = medium.build(p)
                known = curve.build(n, p)
                self.assertEqual(
                    medium.check(known),
                    curve.check(got | {"n": n, "law": "step", "relative_loss": known["relative_loss"]}),
                )
                self.assertTrue(all(v == known[key] for key, v in got.items()))

    def test_random_unequal_widths(self):
        rng = random.Random(6797)
        for _ in range(60):
            n = rng.randint(1, 7)
            low, D, k0 = (Q(rng.randint(1, 15), rng.randint(1, 8)) for _ in range(3))
            A = (n * (low + 5 * D / 2) + Q(1, 50)) / k0
            widths = [Q(rng.randint(1, 15), rng.randint(1, 9)) for _ in range(n)]
            rows = {
                m: [str(k0)] + [str((low + D * ((i % 2) == j)) / w) for i, w in enumerate(widths)]
                for j, m in enumerate(("X", "Y"))
            }
            doc = {"widths": list(map(str, [A] + widths)), "laws": rows}
            medium = integrals.Profile(doc)
            self.assertEqual(medium.U, "Y")
            for p in range(1, 2 * n + 3):
                t = medium.check(medium.build(p))
                self.assertLessEqual(t, medium.optimum(2 * n))
            self.assertEqual(series.certify(doc, series.solve(doc)), medium.optimum(2 * n))

    def test_grouped_and_splittable_cells(self):
        doc = {
            "widths": [10, 20, "1/2", "1/2", 1, 1],
            "ends": [2, 4, 6],
            "laws": {"U": [1, 1, 1, 3, 2, 3], "V": [1, 1, 4, 6, 1, 1]},
        }
        medium = integrals.Profile(doc)
        self.assertEqual((medium.low, medium.D), (2, 3))
        self.assertEqual(medium.check(medium.build(4)), Q(20, 17))
        self.assertEqual(series.certify(doc, series.solve(doc)), Q(20, 17))
        doc["laws"]["U"][2:4] = ["1/2", "7/2"]
        doc["laws"]["V"][2:4] = ["1/4", "39/4"]
        with self.assertRaisesRegex(ValueError, "cross"):
            integrals.Profile(doc)

    def test_invalid_conductivity_and_width_conditions(self):
        for change, why in [
            (lambda d: d["widths"].__setitem__(0, 21), "width condition"),
            (lambda d: d["widths"].__setitem__(1, 0), "width"),
            (lambda d: d["laws"]["X"].__setitem__(0, 1), "common"),
            (lambda d: d["laws"]["X"].__setitem__(4, 0), "nonpositive"),
            (lambda d: d["laws"]["Y"].__setitem__(4, 6), "order or integrals"),
            (lambda d: d.update(ends=[1, 3, 3, 7]), "ends"),
            (lambda d: d.update(interpolation="spline"), "interpolation"),
            (lambda d: d["laws"].pop("Y"), "exactly two"),
            (lambda d: d["laws"]["X"].pop(), "row"),
        ]:
            doc = series.load(self.fixture)
            change(doc)
            with self.assertRaisesRegex(ValueError, why):
                integrals.Profile(doc)

    def test_linear_corruption(self):
        medium = integrals.Profile(series.load(self.fixture))
        for change, why in [
            (lambda d: d.update(budget=False), "positive rod budget"),
            (lambda d: d.update(rods=4), "count"),
            (lambda d: d.update(ratio="1"), "optimum"),
            (lambda d: d["states"][0].reverse(), "terminals"),
            (lambda d: d["materials_and_weights"][1].__setitem__(0, "X"), "currents"),
            (lambda d: d["materials_and_weights"][-1].__setitem__(1, "1/53"), "currents"),
        ]:
            doc = medium.build(3)
            change(doc)
            with self.assertRaisesRegex(ValueError, why):
                medium.check(doc)


class CascadeTests(unittest.TestCase):
    def test_convergence(self):
        for n in [1, 2, 3, 4, 5, 6, 10, 20]:
            last = Q(0)
            for t in [16, 32, 100, 1000, 10000, 100000]:
                doc = cascade.build(n, t)
                gain = cascade.check(doc)
                self.assertLess(last, gain)
                self.assertLess(gain, 2 * n - 1)
                last = gain

    def test_two_ways_to_get_optimum(self):
        for t in (16, 29, 10000):
            for n in (1, 2, 3, 5, 8):
                u, v = cascade.laws(n, t)
                d = {"widths": [1] * (2 * n), "laws": {"U": u, "V": v}}
                w = series.solve(d)
                self.assertEqual(Q(w["S"]), t)
                self.assertEqual(len(w["rods"]), 2)
                self.assertEqual(Q(w["network_upper"]), t * (2 * n - 1))

    def test_negative_controls(self):
        for change, reason in [
            (lambda d: d.update(n=True), "outside range"),
            (lambda d: d.update(t=15), "outside range"),
            (lambda d: d.update(hot=-1), "terminal index"),
            (lambda d: d["nodes"].append(["1/11", "1/13"]), "disconnected"),
            (lambda d: d["nodes"][0].reverse(), "terminals"),
            (lambda d: d["edges"][0].__setitem__(2, 2), "edge range"),
            (lambda d: d["edges"][1].__setitem__(3, "-1"), "geometry"),
            (lambda d: d["edges"][1].__setitem__(3, "1/2"), "imbalance"),
            (lambda d: d["edges"][0].__setitem__(slice(2), d["edges"][0][1::-1]), "orientation"),
            (lambda d: d["edges"].extend(d["edges"]), "terminal flows"),
        ]:
            doc = cascade.build(2, 16)
            change(doc)
            with self.assertRaisesRegex(ValueError, reason):
                cascade.check(doc)


if __name__ == "__main__":
    unittest.main(verbosity=2)
