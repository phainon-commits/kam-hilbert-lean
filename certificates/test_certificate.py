"""Portable standard-library tests for the Fourier-Taylor posterior input."""
from fractions import Fraction as F
import json
import unittest

from generate import form_certificate
from verify import InvalidCertificate, ROOT, RADII, RADIUS, verify


class QuaternionCertificateTests(unittest.TestCase):
    def test_both_radii_against_independent_matrix_products(self):
        for order in range(2, 11, 2):
            baseline = None
            for radius in RADII:
                with self.subTest(order=order, radius=radius):
                    data = form_certificate(order, radius)
                    result = verify(data, expected_radius=radius)
                    self.assertEqual(result["largest_tail_degree"], 2 * order + 1)
                    self.assertGreater(result["tail_rows"], 0)
                    symbolic_data = tuple(data[key] for key in ("kappa", "U", "residual"))
                    if radius == RADIUS:
                        baseline = symbolic_data
                        stored = ROOT / f"order{order:02d}.json"
                        if stored.is_file():
                            self.assertEqual(json.loads(stored.read_bytes()), data)
                    else:
                        self.assertEqual(symbolic_data, baseline)

    def test_mutated_fourth_mass_coefficient_fails_the_equations(self):
        data = form_certificate(4)
        data["kappa"][4][0] = str(F(data["kappa"][4][0]) + 1)
        with self.assertRaisesRegex(InvalidCertificate, "fails at or below order N"):
            verify(data)

    def test_coupling_sign_error_fails_the_equations(self):
        data = form_certificate(4)
        for row in data["U"]["u_I"]:
            row[-2], row[-1] = str(-F(row[-2])), str(-F(row[-1]))
        with self.assertRaisesRegex(InvalidCertificate, "fails at or below order N"):
            verify(data)

    def test_omitting_highest_nonzero_tail_is_rejected(self):
        data = form_certificate(4)
        rows = data["residual"]["R"]
        self.assertTrue(any(row[0] == 9 for row in rows))
        data["residual"]["R"] = [row for row in rows if row[0] != 9]
        with self.assertRaisesRegex(InvalidCertificate, "full residual coefficient mismatch"):
            verify(data)

    def test_claimed_norm_cannot_underestimate_the_tail(self):
        data = form_certificate(4)
        data["norm_upper"]["6/5"]["residual"]["I"] = "0"
        with self.assertRaisesRegex(InvalidCertificate, "below the exact norm"):
            verify(data)

    def test_metadata_cannot_quietly_change_radius(self):
        data = form_certificate(2)
        data["radius"] = "1/10"
        with self.assertRaisesRegex(InvalidCertificate, "wrong problem parameters"):
            verify(data)

    def test_n10_reported_decimal_bounds_at_radius_one_twenty_fifth(self):
        data = form_certificate(10)
        stated = {
            "11/10": (
                ("0.00150422020671", "0.00178179535798", "0.098259523032", "0.111063495516"),
                ("5.110199054e-14", "6.739548127e-14", "6.694073223e-13", "6.588539859e-13"),
                "0.213", "1.447e-12",
            ),
            "6/5": (
                ("0.00200508457502", "0.00237657502717", "0.116943886353", "0.132182510684"),
                ("6.461780254e-14", "8.134581909e-14", "8.131076818e-13", "7.989843126e-13"),
                "0.254", "1.759e-12",
            ),
        }
        self.assertLessEqual(F(data["kappa_upper"]), F("0.00125881924885"))
        for width, (u_bounds, tail_bounds, full_u, full_r) in stated.items():
            norms = data["norm_upper"][width]
            for group, individual, total in (("U", u_bounds, full_u),
                                               ("residual", tail_bounds, full_r)):
                checked_norms = list(map(F, norms[group].values()))
                for certified, bound in zip(checked_norms, individual, strict=True):
                    self.assertLessEqual(certified, F(bound))
                self.assertLessEqual(sum(checked_norms), F(total))


if __name__ == "__main__":
    unittest.main(verbosity=2)

