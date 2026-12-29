"""Finite CI probes for the half-order Schur step, signs, and threshold."""

import cmath
import math
from fractions import Fraction as F


def diagonal(values):
    return tuple(tuple(value if i == j else 0 for j in range(len(values)))
                 for i, value in enumerate(values))


def add(*terms):
    n = len(terms[0][1])
    return tuple(tuple(sum(factor * matrix[i][j] for factor, matrix in terms)
                       for j in range(n)) for i in range(n))


def multiply(left, right):
    n = len(left)
    return tuple(tuple(sum(left[i][k] * right[k][j] for k in range(n))
                       for j in range(n)) for i in range(n))


def adjoint(matrix):
    n = len(matrix)
    return tuple(tuple(matrix[j][i].conjugate() for j in range(n))
                 for i in range(n))


def commute(left, right):
    return add((1, multiply(left, right)), (-1, multiply(right, left)))


def error(left, right):
    return max(abs(a - b) for row_a, row_b in zip(left, right)
               for a, b in zip(row_a, row_b))


def exponential(matrix, time=1):
    term = diagonal((1,) * len(matrix))
    total = term
    for order in range(1, 24):
        term = add((time / order, multiply(term, matrix)),)
        total = add((1, total), (1, term))
    return total


def conjugate(matrix, generator, time=1):
    return multiply(multiply(exponential(generator, -time), matrix),
                    exponential(generator, time))


def evaluate(modes, angle, derivative=False):
    return add(*((cmath.exp(1j * k * angle) * (1j * k if derivative else 1),
                  matrix) for k, matrix in modes.items()))


def fixture(n):
    eps, alpha, omega = 0.023, 1.37, 0.73
    eigenvalues = tuple(alpha * j * j + eps * math.sqrt(j + 1) / 5 for j in range(n))

    def entry(i, j, offset, imaginary):
        if i == j:
            return 0
        size = ((i + 1) * (j + 1)) ** 0.25 / 6
        real = math.cos(i - j + offset)
        imag = math.sin(i + 2 * j + offset) if imaginary else 0
        return size * complex(real, imag)

    positive = tuple(tuple(entry(i, j, 0.32, True) for j in range(n)) for i in range(n))
    static = tuple(tuple(entry(i, j, 0, False) for j in range(n)) for i in range(n))
    modes = {-1: adjoint(positive), 0: static, 1: positive}
    generator = {}
    for k, matrix in modes.items():
        generator[k] = tuple(tuple(
            0 if i == j else -eps * matrix[i][j] / (eigenvalues[i] - eigenvalues[j] - k * omega)
            for j in range(n)) for i in range(n))
    return eps, omega, diagonal(eigenvalues), modes, generator


def check_first_step():
    matrix_errors, derivative_errors, wrong_errors = [], [], []
    step = 1e-6
    for n in (4, 6, 8):
        eps, omega, static, modes, generators = fixture(n)
        for angle in (0.2, 0.9, 2.2):
            unbounded = add((eps, evaluate(modes, angle)),)
            bounded = diagonal(tuple(eps * math.cos(angle + i) / 9 for i in range(n)))
            x = evaluate(generators, angle)
            dx = evaluate(generators, angle, derivative=True)
            balance = add((1, commute(static, x)), (1j * omega, dx))
            matrix_errors.append(error(balance, add((-1, unbounded),)))
            assert error(adjoint(x), add((-1, x),)) < 1e-12

            commutator = commute(unbounded, x)
            panels = 24
            quadrature = []
            for index in range(panels + 1):
                point = index / panels
                factor = 1 if index in (0, panels) else (4 if index % 2 else 2)
                quadrature.append((point * factor / (3 * panels),
                                   conjugate(commutator, x, point)))
            expected = add((1, static), (1, conjugate(bounded, x)), (1, add(*quadrature)))

            upper = exponential(evaluate(generators, angle + step))
            lower = exponential(evaluate(generators, angle - step))
            derivative = add((1 / (2 * step), upper), (-1 / (2 * step), lower))
            correction = multiply(exponential(x, -1), derivative)
            frozen = conjugate(add((1, static), (1, unbounded), (1, bounded)), x)
            derivative_errors.append(error(add((1, frozen), (1j * omega, correction)), expected))
            wrong_errors.append(error(add((1, frozen), (-1j * omega, correction)), expected))
    assert max(matrix_errors) < 1e-12
    assert max(derivative_errors) < 3e-8
    assert max(wrong_errors) > 0.001
    print(f"9 weighted first-step probes: homological {max(matrix_errors):.3g}, "
          f"exact remainder {max(derivative_errors):.3g}, wrong sign {max(wrong_errors):.3g}")


def check_weighted_rows():
    omega = 0.73
    n = 48
    high_count = 0
    for alpha in (1.1, 1.37, 1.9):
        eigenvalue = [alpha * j * j + 0.01 * math.sqrt(1 + j) for j in range(n)]
        for k in range(-2, 3):
            denominators = {
                (i, j): eigenvalue[i] - eigenvalue[j] - k * omega
                for i in range(n) for j in range(n) if i != j
            }
            delta = min(1, *(abs(value) for value in denominators.values()))
            assert delta > 0
            for i in range(n):
                row = math.sqrt(sum(((1 + i) / denominators[i, j]) ** 2
                                    for j in range(n) if i != j))
                assert row <= 40 * (1 + abs(omega)) * (1 + abs(k)) / delta
                if 1 + i >= 8 * (1 + abs(omega)) * (1 + abs(k)):
                    assert row <= 8
                    high_count += 1
    assert high_count > 0
    print(f"Weighted Schur rows: {high_count} in the high-index branch")


def check_threshold():
    eps = F(1, 17)
    alpha = F(3, 2)
    order_three_quarters = []
    for square_root in (2, 4, 8, 16, 32):
        j = square_root**2
        gap = alpha * (2 * j + 1)
        half_order = 2 * eps**2 * j / gap
        three_quarters = 2 * eps**2 * square_root**3 / gap
        assert half_order < eps**2 / alpha
        order_three_quarters.append(three_quarters)
    assert order_three_quarters[-1] > 8 * order_three_quarters[0]
    print("Exact adjacent-block commutator checks at orders 1/2 and 3/4")


if __name__ == "__main__":
    check_first_step()
    check_weighted_rows()
    check_threshold()
