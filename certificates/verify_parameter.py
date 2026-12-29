"""Independent checks for the finite constants and rotation signs in parameter-mass.md."""
from fractions import Fraction as F
import itertools
import math
import random
import unittest


D = ((0, 1), (1, 0))
R = ((1, 0), (0, -1))
I_GR = ((0, 1j), (-1j, 0))
IDENTITY = ((1, 0), (0, 1))


def mat_add(left, right):
    return tuple(tuple(a + b for a, b in zip(u, v)) for u, v in zip(left, right))


def mat_product(left, right):
    return tuple(tuple(sum(a * b for a, b in zip(row, column))
                       for column in zip(*right)) for row in left)


def mat_scale(scalar, matrix):
    return tuple(tuple(scalar * entry for entry in row) for row in matrix)


def adjoint(matrix):
    return tuple(tuple(entry.conjugate() for entry in column)
                 for column in zip(*matrix))


def pull(matrix, axis, angle, directional_derivative):
    rotation = mat_add(mat_scale(math.cos(angle / 2), IDENTITY),
                       mat_scale(1j * math.sin(angle / 2), axis))
    conjugate = mat_product(mat_product(adjoint(rotation), matrix), rotation)
    return mat_add(conjugate, mat_scale(-directional_derivative, axis))


def coefficients(matrix):
    return matrix[0][1].real, matrix[0][0].real, matrix[0][1].imag


def formula(p, q, delta, u, v, w):
    offset = (p - delta) * (math.cos(v) - 1) - q * math.sin(v)
    next_p = ((p - delta) * (math.cos(u) - 1) + offset * math.cos(u)
              - delta * u * math.sin(u))
    transverse = p * math.sin(v) - delta * (math.sin(v) - v)
    transverse += q * (math.cos(v) - 1)
    imaginary = (delta * (math.sin(u) - u) - p * math.sin(u)
                 - offset * math.sin(u) - delta * u * (math.cos(u) - 1))
    next_qt = complex(transverse, imaginary) * complex(math.cos(w), math.sin(w))
    return next_p - delta, next_qt.real, next_qt.imag


class ParameterChecks(unittest.TestCase):
    def test_exact_budget(self):
        for sigma, tau in ((6, 6), (6, 7), (37, 8), (15, 15)):
            step = 2 ** max(sigma, 2 * tau)
            decrease = 2 * step ** 2
            for gamma in (F(1), F(1, 10000)):
                h_bound, c_bound = F(7, 2), F(11, 2)
                inverse = c_bound / gamma
                initial = 1 / (64 * h_bound * decrease * inverse ** 2)
                supplied = initial / 4
                with self.subTest(sigma=sigma, tau=tau, gamma=gamma):
                    self.assertLessEqual(32 * inverse * initial, F(1, 4))
                    self.assertLessEqual(initial / (4 * decrease * gamma), F(1, 2))
                    self.assertLessEqual(inverse * initial / 4, F(1, 2))
                    for budget in (initial, supplied):
                        for n in (0, 1, 2, 8, 30):
                            angle = inverse * budget / (4 * (2 * step) ** n)
                            residual = 64 * h_bound * angle ** 2
                            self.assertLessEqual(residual, budget / (16 * decrease ** (n + 1)))
                        start_angle = inverse * budget / 4
                        all_scalar_changes = 128 * h_bound * start_angle ** 2
                        all_scalar_changes /= 1 - F(1, (2 * step) ** 2)
                        self.assertLessEqual(all_scalar_changes, 16 * h_bound * inverse ** 2 * budget ** 2)

    def test_rotation_signs_against_direct_matrix_pullback(self):
        rng = random.Random(2640)
        for _ in range(32):
            p, q, t, u, v, w = [rng.uniform(-0.25, 0.25) for _ in range(6)]
            delta = rng.uniform(0.125, 3)
            seed = mat_add(mat_scale(p - delta, D),
                           mat_add(mat_scale(q, R), mat_scale(t, I_GR)))
            at_first_axis = pull(seed, I_GR, v, t + delta * u)
            at_second_axis = pull(at_first_axis, R, u, q - delta * v)
            at_third_axis = pull(at_second_axis, D, w, p)
            for direct, expanded in zip(coefficients(at_third_axis), formula(p, q, delta, u, v, w)):
                self.assertAlmostEqual(direct, expanded, places=13)

    def test_dyadic_count_in_compact_slab(self):
        dimension = 2
        axis_value = 1
        omega = math.sqrt(2)
        right = F(7, 4)
        slab = float(right + 3)
        m_bound = math.floor(2 * slab / axis_value) + 1
        for r in range(7):
            largest = 2 ** (r + 1) - 1
            points = itertools.product(range(-largest, largest + 1), repeat=2)
            eligible = sum(
                2 ** r <= 1 + abs(k) + abs(l) < 2 ** (r + 1)
                and abs(k + l * omega) <= slab
                for k, l in points
            )
            self.assertLessEqual(eligible, m_bound * (5 * 2 ** r) ** (dimension - 1))

    def test_endpoint_shift_matters_even_with_no_frequency_gaps(self):
        left, right, shift = F(1), F(2), F(1, 10)
        translated_left, translated_right = left - shift, right - shift
        uncovered = right - left - (min(right, translated_right) - max(left, translated_left))
        self.assertEqual(uncovered, shift)
        self.assertLessEqual(uncovered, 2 * shift)

    def test_physical_gap_bound_including_both_endpoints(self):
        target_family = ((F(11, 10), F(6, 5)), (F(7, 5), F(8, 5)), (F(17, 10), F(9, 5)))
        left, right = F(1), F(2)
        correction_slope, correction_offset = F(1, 5), F(-3, 10)

        def shift(x):
            return x - (correction_slope * x + correction_offset)

        retained_target = sum(b - a for a, b in target_family)
        retained_mass = sum(min(right, shift(b)) - max(left, shift(a))
                            for a, b in target_family)
        endpoint_displacement = max(
            abs(correction_slope * x + correction_offset)
            for interval in target_family for x in interval
        )
        upper_bound = (1 + correction_slope) * (right - left - retained_target)
        upper_bound += 2 * endpoint_displacement
        self.assertGreater(right - left - retained_mass, right - left - retained_target)
        self.assertLessEqual(right - left - retained_mass, upper_bound)


if __name__ == "__main__":
    unittest.main(verbosity=2)

