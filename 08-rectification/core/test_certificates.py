"""Adversarial checks. Only in-memory copies are changed."""

from copy import deepcopy
from fractions import Fraction as F
import unittest

from verify import DATA, read, check_lower, check_upper
import robust


class CertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.mesh = read(DATA / "equal_upper.json")
        cls.graph = read(DATA / "bridge.json")

    def broken_mesh(self, modify, why):
        doc = deepcopy(self.mesh)
        modify(doc)
        with self.assertRaisesRegex(ValueError, why):
            check_upper(doc)

    def broken_graph(self, modify, why):
        doc = deepcopy(self.graph)
        modify(doc)
        with self.assertRaisesRegex(ValueError, why):
            check_lower(doc)

    def test_missing_face(self):
        self.broken_mesh(lambda d: d["faces"].pop(15), "unpaired|unused|area")

    def test_reversed_face(self):
        self.broken_mesh(lambda d: d["faces"][0].reverse(), "clockwise")

    def test_boundary_damage(self):
        self.broken_mesh(lambda d: d["points"][0].__setitem__(0, 1), "unpaired|area|corner|boundary")

    def test_disrupted_controls(self):
        self.broken_mesh(lambda d: d["controls"][0].__setitem__(0, -(10**25)), "diagonal|determinant")

    def test_duplicate_control(self):
        self.broken_mesh(lambda d: d["controls"].append([0, 0]), "coverage count")

    def test_bad_degree(self):
        self.broken_mesh(lambda d: d.update(degree=0), "degree")

    def test_changed_library(self):
        self.broken_mesh(lambda d: d.update(bands=[0, 1, 3, 4]), "band mismatch")

    def test_broken_forward_law(self):
        self.broken_graph(lambda d: d["edges"][0].__setitem__(3, d["edges"][0][3] + 1), "Fourier law")

    def test_broken_reverse_law(self):
        self.broken_graph(lambda d: d["edges"][1].__setitem__(4, d["edges"][1][4] + 1), "Fourier law")

    def test_wrong_material(self):
        self.broken_graph(lambda d: d["edges"][3].__setitem__(2, "A"), "Fourier law")

    def test_wrong_balance_with_exact_law(self):
        self.broken_graph(lambda d: d["edges"].append(d["edges"][0]), "Kirchhoff")

    def test_wrong_temperature(self):
        self.broken_graph(lambda d: d["nodes"][0].__setitem__(1, 11), "terminal")

    def test_extra_vertex(self):
        self.broken_graph(lambda d: d["nodes"].append(d["nodes"][-1].copy()), "disconnected")

    def test_reverse_terminal(self):
        self.broken_graph(lambda d: d["totals"].reverse(), "terminal balance")

    def test_two_laws(self):
        q, _ = check_lower(read(DATA / "two_laws.json"))
        self.assertEqual(q - 3, F(1, 107))

    def test_smooth_transition(self):
        for e in (robust.EPS, robust.EPS / 4):
            for x in (0, e / 2, e, 2 * e):
                self.assertEqual(robust.integrated_step(x, e) - robust.integrated_step(-x, e), x)
        self.assertEqual(robust.K("C", F(65, 4)), 32)
        self.assertEqual(robust.K("C", 19), 208)
        _, low, high, limit = robust.certificate()
        self.assertGreater(low / high, F(41559, 10000))
        self.assertEqual(limit, F(404, 99))


if __name__ == "__main__":
    unittest.main(verbosity=2)
