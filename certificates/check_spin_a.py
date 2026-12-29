import math
from fractions import Fraction as Q


ONE = ((1, 0), (0, 1))
S_D = ((0, 1), (1, 0))
S_R = ((1, 0), (0, -1))
S_I = ((0, 1j), (-1j, 0))


def add(*terms):
    return tuple(tuple(sum(weight * matrix[a][b] for weight, matrix in terms)
                       for b in range(2)) for a in range(2))


def multiply(left, right):
    return tuple(tuple(sum(left[a][i] * right[i][b] for i in range(2))
                       for b in range(2)) for a in range(2))


def row_of(matrix):
    return (2 * matrix[0][1].real,
            (matrix[0][0] - matrix[1][1]).real,
            2 * matrix[0][1].imag)


def cross(first, second):
    return tuple(first[(i + 1) % 3] * second[(i + 2) % 3]
                 - first[(i + 2) % 3] * second[(i + 1) % 3] for i in range(3))


def gram_limit(x, gradient, mass_gradient):
    coefficients = zip((mass_gradient, *gradient), (ONE, S_D, S_R, S_I))
    field = add(*((2j * value, matrix) for value, matrix in coefficients))
    velocity = tuple(tuple(sum(field[a][b] * x[b][k] for b in range(2))
                           for k in range(len(x[a]))) for a in range(2))
    gram = tuple(tuple(sum(u * v.conjugate() for u, v in zip(x[a], x[b]))
                       for b in range(2)) for a in range(2))
    direct = tuple(tuple(sum(du * v.conjugate() + u * dv.conjugate()
                             for u, v, du, dv in zip(x[a], x[b], velocity[a], velocity[b]))
                         for b in range(2)) for a in range(2))
    matrix_commutator = add((1, multiply(field, gram)), (-1, multiply(gram, field)))
    expected = tuple(-4 * value for value in cross(gradient, row_of(gram)))
    assert direct == matrix_commutator
    assert row_of(direct) == expected
    assert direct[0][0] + direct[1][1] == 0
    assert sum(u * v for u, v in zip(row_of(gram), expected)) == 0
    return row_of(gram), row_of(direct)


def check_gram():
    # Small Gaussian integer inputs keep all arithmetic exact in this check.
    _, generic = gram_limit(((1 + 1j, 2), (2 - 1j, 1 + 1j)), (2, -1, 3), 3)
    assert generic != tuple(-value for value in generic)
    rank_one, rank_one_speed = gram_limit(((1,), (1j,)), (0, 2, 0), 0)
    assert rank_one == (0, 0, -2)
    assert rank_one_speed[0] == 16
    return rank_one_speed[0]


def check_averages():
    a, b, nu, twist = Q(1, 8), Q(1, 5), Q(13, 10), Q(7, 16)
    averages = [Q(0), Q(0)]
    # Degree-two trigonometric polynomials have exact four-point averages.
    for sine, cosine in ((0, 1), (1, 0), (0, -1), (-1, 0)):
        p, q = 1 - a * sine, -b * sine
        e1, e2 = -twist * b * cosine + nu * a * sine, nu * b * sine
        averages[0] += (p * e2 - q * e1) / 4
        averages[1] += (p * e2 + q * e1) / 4
    assert averages == [0, -a * b * nu]
    eta = Q(3, 32)
    c = eta / twist
    assert eta - twist * c == 0
    assert eta + twist * c == 2 * eta
    return averages[1], 2 * eta


def pointwise_values(theta, alpha, omega, nu, eps, twist):
    u = 0.037 * math.cos(theta + alpha) + 0.019 * math.sin(alpha)
    u_alpha = -0.037 * math.sin(theta + alpha) + 0.019 * math.cos(alpha)
    u_flow = -0.037 * (omega + nu) * math.sin(theta + alpha) + 0.019 * nu * math.cos(alpha)
    v = 0.028 * math.sin(theta - 2 * alpha) + 0.013 * math.cos(alpha)
    v_alpha = -0.056 * math.cos(theta - 2 * alpha) - 0.013 * math.sin(alpha)
    v_flow = 0.028 * (omega - 2 * nu) * math.cos(theta - 2 * alpha)
    v_flow -= 0.013 * nu * math.sin(alpha)
    p, q = 1 + u_alpha, v_alpha
    trig = theta + alpha + u
    flow1 = nu - twist * v + eps * math.cos(trig) * (1 + 2 * v)
    flow2 = eps * math.sin(trig) * (1 + v + v * v)
    h_yy = -twist + 2 * eps * math.cos(trig)
    x11 = -eps * math.sin(trig) * (1 + 2 * v)
    x21 = eps * math.cos(trig) * (1 + v + v * v)
    return ((p, 0), (q, 1 / p)), (flow1 - nu - u_flow, flow2 - v_flow), (
        (x11, h_yy), (x21, -x11))


def check_reduction():
    omega, nu, eps, twist = 1.21, 0.73, 0.018, 0.47
    step = 1e-6
    errors, antipode_errors = [], []
    for index in range(1, 21):
        theta, alpha = index / 8, (index * index + 3) / 13
        params = (omega, nu, eps, twist)
        matrix, _, tensor = pointwise_values(theta, alpha, *params)
        p, q = matrix[0][0], matrix[1][0]
        upper_flow = pointwise_values(theta + omega * step, alpha + nu * step, *params)[0]
        lower_flow = pointwise_values(theta - omega * step, alpha - nu * step, *params)[0]
        derivative = add((1 / (2 * step), upper_flow), (-1 / (2 * step), lower_flow))
        inverse = ((1 / p, 0), (-q, p))
        actual = multiply(inverse, add((1, multiply(tensor, matrix)), (-1, derivative)))
        upper_alpha = pointwise_values(theta, alpha + step, *params)[1]
        lower_alpha = pointwise_values(theta, alpha - step, *params)[1]
        e1_a, e2_a = tuple((up - down) / (2 * step)
                            for up, down in zip(upper_alpha, lower_alpha))
        expect = ((e1_a / p, tensor[0][1] / (p * p)),
                  (p * e2_a - q * e1_a, -e1_a / p))
        wrong = (expect[0], (expect[1][0], e1_a / p))
        errors.append(max(abs(actual[a][b] - expect[a][b])
                          for a in range(2) for b in range(2)))
        antipode_errors.append(abs(actual[1][1] - wrong[1][1]))
    assert max(errors) < 1e-9, max(errors)
    assert max(antipode_errors) > 1e-3
    return max(errors), max(antipode_errors)


def check_budgets_and_lengths():
    n, tau = 2, 2
    exponent = 2 * tau + n + 2
    bandwidth = Q(1, 16)
    l0 = 6 * 3 ** n * math.factorial(exponent - 1) / bandwidth ** exponent
    j_constant = 65536 * l0 ** 4 / bandwidth
    weight = 2 ** (4 * exponent + 1)
    first = 1 / (2 * j_constant * weight)
    assert 1296 * l0 ** 2 * first / bandwidth < Q(1, 16)
    assert 1 - 6 * bandwidth > Q(1, 2)
    assert 972 + 324 ** 2 // 2 < 65536

    beta = Q(7, 2)
    gap = Q(3, 4)
    displacement_left, displacement_right = Q(1, 64), -Q(1, 64)
    physical = gap / beta + displacement_left - displacement_right
    assert physical > gap / beta
    assert physical <= gap * (1 / beta + Q(1, 15))
    return physical, gap / beta


def main():
    speed = check_gram()
    wrong_average, wrong_correction = check_averages()
    matrix_error, wrong_error = check_reduction()
    physical, naive = check_budgets_and_lengths()
    print(f"Exact Gram cases 2/2; rank-one axial velocity {speed:g}")
    print(f"Exact mean fixtures 2/2; wrong mean {wrong_average}, wrong correction {wrong_correction}")
    print(f"Finite-difference Newton cases 20/20; maximum error {matrix_error:.3g}")
    print(f"Wrong diagonal sign gives error {wrong_error:.3g}")
    print(f"Exact budget/slice cases 2/2; physical gap {physical}, naive gap {naive}")


if __name__ == "__main__":
    main()
