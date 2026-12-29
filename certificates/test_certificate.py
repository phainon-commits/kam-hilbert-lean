"""Standard-library positive, compatibility, and negative tests for GitHub CI."""
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from generate import DEFAULT_RADIUS, RADII, ROOT, form_certificate, write_certificate
from verify import InvalidCertificate, read_bounded, verify


class QuaternionCertificateTests(unittest.TestCase):
    def test_both_parities_of_order_and_every_radius(self):
        for order in (2, 5, 8):
            baseline = None
            for radius in RADII:
                with self.subTest(order=order, radius=radius):
                    data = form_certificate(order, radius)
                    evidence = verify(data, expected_radius=radius)
                    self.assertGreater(evidence["residual_coefficients"], 0)
                    self.assertLessEqual(evidence["residual_degree"], 2 * order + 1)
                    if order % 2 == 0:
                        self.assertEqual(evidence["residual_degree"], 2 * order + 1)
                    coefficients = tuple(data[name] for name in ("U", "kappa", "residual"))
                    if baseline is None:
                        baseline = coefficients
                    else:
                        self.assertEqual(baseline, coefficients)

    def test_file_streaming_matches_the_original_json_schema(self):
        radius = F(1, 10)
        with TemporaryDirectory(dir=ROOT) as location:
            path = Path(location) / "test.json"
            write_certificate(path, 5, radius)
            on_disk = read_bounded(path)
            self.assertEqual(on_disk, form_certificate(5, radius))
            self.assertEqual(verify(on_disk, expected_radius=radius)["order"], 5)

    def test_previous_certificate_if_present(self):
        for degree in (2, 4, 6, 8, 10):
            path = ROOT.parent / "sol-quat" / f"order{degree:02d}.json"
            if path.is_file():
                with self.subTest(degree=degree):
                    legacy = read_bounded(path)
                    self.assertEqual(verify(legacy)["order"], degree)
                    current = form_certificate(degree)
                    for key in ("kappa", "U", "residual"):
                        self.assertEqual(legacy[key], current[key])

    def test_wrong_quadratic_correction_is_rejected(self):
        data = form_certificate(2)
        data["kappa"][2][0] = "1"
        with self.assertRaisesRegex(InvalidCertificate, "wrong kappa_2"):
            verify(data)

    def test_wrong_fourth_correction_breaks_the_equation(self):
        data = form_certificate(4)
        data["kappa"][4][0] = str(F(data["kappa"][4][0]) + 1)
        with self.assertRaisesRegex(InvalidCertificate, "fails at or below order N"):
            verify(data)

    def test_wrong_pauli_sign_breaks_the_equation(self):
        data = form_certificate(4)
        for row in data["U"]["u_I"]:
            row[-2], row[-1] = str(-F(row[-2])), str(-F(row[-1]))
        with self.assertRaisesRegex(InvalidCertificate, "fails at or below order N"):
            verify(data)

    def test_complete_residual_detects_removed_highest_degree(self):
        data = form_certificate(4)
        rows = data["residual"]["R"]
        self.assertTrue(any(row[0] == 9 for row in rows))
        data["residual"]["R"] = [row for row in rows if row[0] != 9]
        with self.assertRaisesRegex(InvalidCertificate, "unsupplied residual"):
            verify(data)

    def test_degree_beyond_two_n_plus_one_is_rejected(self):
        data = form_certificate(2)
        data["residual"]["R"].append([7, -1, -1, "1", "0"])
        with self.assertRaisesRegex(InvalidCertificate, "residual exceeds bound"):
            verify(data)

    def test_duplicate_row_is_rejected(self):
        data = form_certificate(2)
        data["U"]["w"].insert(0, data["U"]["w"][0][:])
        with self.assertRaisesRegex(InvalidCertificate, "duplicated"):
            verify(data)

    def test_quadratic_fourier_parity_is_checked(self):
        data = form_certificate(2)
        row = data["U"]["u_R"][0]
        row[1] = 0
        with self.assertRaisesRegex(InvalidCertificate, "incorrect lattice parity"):
            verify(data)

    def test_understated_tail_bound_is_rejected(self):
        data = form_certificate(4)
        data["norm_upper"]["6/5"]["residual"]["I"] = "0"
        with self.assertRaisesRegex(InvalidCertificate, "bound falls below"):
            verify(data)

    def test_radius_mismatch_and_order_limit_are_rejected(self):
        with self.assertRaisesRegex(InvalidCertificate, "wrong order or radius"):
            verify(form_certificate(2, F(1, 10)), expected_radius=DEFAULT_RADIUS)
        with self.assertRaises(ValueError):
            form_certificate(21)


if __name__ == "__main__":
    unittest.main(verbosity=2)

