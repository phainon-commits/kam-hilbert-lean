"""Standalone probes for posterior identities and the optimal resonance cost."""

from fractions import Fraction as F
import math


D = ((0, 1), (1, 0))
R = ((1, 0), (0, -1))
I = ((0, 1j), (-1j, 0))
ONE = ((1, 0), (0, 1))


def combine(*terms):
    return tuple(tuple(sum(factor * matrix[a][b] for factor, matrix in terms)
                       for b in range(2)) for a in range(2))


def multiply(left, right):
    return tuple(tuple(sum(left[a][c] * right[c][b] for c in range(2))
                       for b in range(2)) for a in range(2))


def adjoint(matrix):
    return tuple(tuple(matrix[b][a].conjugate() for b in range(2))
                 for a in range(2))


def difference(left, right):
    return max(abs(left[a][b] - right[a][b]) for a in range(2) for b in range(2))


def size(matrix):
    return math.sqrt(sum(abs(entry) ** 2 for row in matrix for entry in row))


def determinant(matrix):
    return matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]


def axis_of_a(matrix):
    return (matrix[0][1] + matrix[1][0]) / 1j


def check_posterior_signs():
    # Small Gaussian integer numerators make these matrix products exact.
    w, d, r, t, q = 7, 2, -3, 5, -4
    u = combine((w, ONE), (1j * d, D), (1j * r, R), (1j * t, I))
    forcing = combine((1j / 2, D), (1j * q / 2, R))
    det = determinant(u)
    assert det == w * w + d * d + r * r + t * t
    pulled_numerator = multiply(multiply(adjoint(u), forcing), u)
    axis = axis_of_a(pulled_numerator) - det
    assert axis == -2 * (r * r + t * t) + 2 * q * (d * r - w * t)
    scalar, ed, er, ei = 11, -2, 7, -1
    defect = combine((scalar, ONE), (1j * ed, D), (1j * er, R), (1j * ei, I))
    derivative = multiply(adjoint(u), defect)
    assert derivative[0][0] + derivative[1][1] == 2 * (w * scalar + d * ed + r * er + t * ei)

    # Matrix degree-two computation in Q(sqrt(2)) independent of saved coefficients.
    shifted_plus = (-F(11, 4), -F(2))
    shifted_minus = (-F(11, 4), F(2))
    def inverse(entry):
        real, root = entry
        denominator = real * real - 2 * root * root
        return real / denominator, -root / denominator
    coefficient = tuple((first + second) / 16
                        for first, second in zip(inverse(shifted_plus), inverse(shifted_minus)))
    assert coefficient == (F(11, 14), 0)
    print("Exact posterior checks: determinant derivative, axis numerator, kappa_2")


def check_axis_mean():
    # Trigonometric probe: all harmonics have size at most four; a 16-point mean is exact
    # in real arithmetic, with rounding only from sin/cos evaluations.
    x, c, d, r, t, q = (F(1, 8), F(2, 7), F(3, 11), F(-1, 5), F(1, 3), F(-4, 9))
    expected_det = (r * r + t * t) * x ** 2 / 2 + (c * c + d * d) * x ** 4 / 2
    expected_axis = -(r * r + t * t + q * t) * x ** 2 + q * (d * r - c * t) * x ** 4 / 2
    sums = [0.0, 0.0]
    count = 16
    for k in range(count):
        angle = 2 * math.pi * k / count
        wv = 1 + float(c * x * x) * math.cos(2 * angle)
        dv = float(d * x * x) * math.sin(2 * angle)
        rv = float(r * x) * math.sin(angle)
        tv = float(t * x) * math.cos(angle)
        qv = float(q * x) * math.cos(angle)
        sums[0] += wv * wv + dv * dv + rv * rv + tv * tv - 1
        sums[1] += -2 * (rv * rv + tv * tv) + 2 * qv * (dv * rv - wv * tv)
    assert abs(sums[0] / count - expected_det) < 1e-13
    assert abs(sums[1] / count - expected_axis) < 1e-13
    print("Independent determinant and axis mean probes")


def check_optimal_rotation():
    a_k = 0.25
    errors = []
    wrong_basis = []
    def largest(M):
        a,b=M[0]
        c,d=M[1]
        assert abs(b-c.conjugate()) < 1e-14 and abs((a+d)-1) < 1e-14
        return (a.real+d.real+math.hypot(a.real-d.real, 2*abs(b)))/2
    def projection(row):
        return tuple(tuple(row[a] * row[b].conjugate() for b in range(2))
                     for a in range(2))
    for detuning in (-1.7, -0.5, -0.1, 0.0, 0.1, 0.5, 1.7):
        ell = math.hypot(a_k, detuning)
        sigma = -1 if detuning < 0 else 1
        rho = abs(detuning) / ell
        direction = combine((detuning / ell, D), (a_k / ell, R))
        unitary = combine((1, ONE), (sigma, multiply(direction, D)))
        unitary = combine((1 / math.sqrt(2 * (1 + rho)), unitary),)
        assert difference(multiply(adjoint(unitary), unitary), ONE) < 1e-13
        assert difference(multiply(multiply(unitary, D), adjoint(unitary)),
                          combine((sigma, direction),)) < 1e-13
        predicted = math.sqrt(2 - 2 * math.sqrt((1 + rho) / 2))
        first = combine((1 / math.sqrt(2), ONE),)
        reference = multiply(adjoint(unitary), first)
        count = 32
        average = ((0, 0), (0, 0))
        wrong = ((0, 0), (0, 0))
        for index in range(count):
            angle = math.pi * index / count
            physical = combine((math.cos(angle), ONE), (1j * math.sin(angle), direction))
            axial = combine((math.cos(angle), ONE), (1j * sigma * math.sin(angle), D))
            actual = multiply(physical, first)
            free = multiply(axial, reference)
            errors.append(abs(size(combine((1, actual), (-1, free))) - predicted))
            # D is X in these coordinates. The positive D row is (1,1)/sqrt(2).
            row = tuple((physical[0][k]+physical[1][k])/math.sqrt(2) for k in range(2))
            average = combine((1, average), (1 / count, projection(row)))
            wrong = combine((1, wrong), (1 / count, projection(physical[0])))
        assert abs(largest(average) - (1 + rho) / 2) < 1e-12
        assert abs(largest(wrong) - (1 + a_k / ell) / 2) < 1e-12
        wrong_basis.append(abs(largest(wrong)-(1+rho)/2))
    assert max(wrong_basis)>0.49
    print(f"Rejected standard-basis row; maximum discrepancy {max(wrong_basis):.3g}")
    assert max(errors) < 1e-12
    print(f"Seven detunings, 224 optimal reference comparisons; maximum error {max(errors):.3g}")


if __name__ == "__main__":
    check_posterior_signs()
    check_axis_mean()
    check_optimal_rotation()
