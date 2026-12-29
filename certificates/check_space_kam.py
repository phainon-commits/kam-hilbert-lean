"""Finite probes for the adjoint remainder, signs, and parameter windows."""

import cmath
import math
from fractions import Fraction


def diagonal(values):
    return tuple(tuple(value if i == j else 0 for j in range(len(values)))
                 for i, value in enumerate(values))


def combine(*terms):
    n = len(terms[0][1])
    return tuple(tuple(sum(scale * matrix[i][j] for scale, matrix in terms)
                       for j in range(n)) for i in range(n))


def multiply(left, right):
    n = len(left)
    return tuple(tuple(sum(left[i][k] * right[k][j] for k in range(n))
                       for j in range(n)) for i in range(n))


def adjoint(matrix):
    n = len(matrix)
    return tuple(tuple(matrix[j][i].conjugate() for j in range(n)) for i in range(n))


def commute(left, right):
    return combine((1, multiply(left, right)), (-1, multiply(right, left)))


def error(left, right):
    return max(abs(a - b) for row_a, row_b in zip(left, right)
               for a, b in zip(row_a, row_b))


def exponential(matrix, scalar=1):
    term = diagonal((1,) * len(matrix))
    total = term
    for order in range(1, 24):
        term = combine((scalar / order, multiply(term, matrix)),)
        total = combine((1, total), (1, term))
    return total


def evaluate(modes, angle, derivative=False):
    return combine(*((cmath.exp(1j * k * angle) * (1j * k if derivative else 1),
                      matrix) for k, matrix in modes.items()))


def make_fixture(n):
    diagonal_values = tuple(1.37 * j * j for j in range(n))
    cosine = tuple(tuple(0.003 * complex(math.sin(i + 2 * j), math.cos(2 * i + j))
                         for j in range(n)) for i in range(n))
    offset = tuple(tuple(0.002 * math.cos(i - j)
                         for j in range(n)) for i in range(n))
    modes = {-1: adjoint(cosine), 0: offset, 1: cosine}
    diagonal_mode = diagonal(tuple(offset[j][j] for j in range(n)))
    omega = 0.7
    generators = {}
    for k, matrix in modes.items():
        generators[k] = tuple(
            tuple(0 if k == 0 and i == j else
                  -matrix[i][j] / (diagonal_values[i] - diagonal_values[j] - k * omega)
                  for j in range(n)) for i in range(n))
    return diagonal(diagonal_values), diagonal_mode, modes, generators, omega


def conjugate(matrix, generator, time=1):
    return multiply(multiply(exponential(generator, -time), matrix),
                    exponential(generator, time))


def check_homological_and_remainder():
    exact_errors, differential_errors, wrong_sign_errors = [], [], []
    for n in (3, 6, 9):
        free, average, modes, generators, omega = make_fixture(n)
        for angle in (0.2, 0.9, 2.2):
            perturbation = evaluate(modes, angle)
            generator = evaluate(generators, angle)
            derivative = evaluate(generators, angle, derivative=True)
            off_diagonal = combine((1, perturbation), (-1, average))
            balance = combine((1, commute(free, generator)), (1j * omega, derivative))
            exact_errors.append(error(balance, combine((-1, off_diagonal),)))
            assert error(adjoint(generator), combine((-1, generator),)) < 1e-13

            panels = 16
            integral_terms = []
            for step_index in range(panels + 1):
                point = step_index / panels
                difference = combine((1, conjugate(off_diagonal, generator, point)),
                                     (-1, off_diagonal))
                weight = 1 if step_index in (0, panels) else (4 if step_index % 2 else 2)
                integral_terms.append((weight / (3 * panels), difference))
            integral = combine(*integral_terms)
            new_remainder = combine((1, conjugate(perturbation, generator)),
                                    (-1, perturbation), (-1, integral))
            expected = combine((1, free), (1, average), (1, new_remainder))
            step = 1e-6
            upper = exponential(evaluate(generators, angle + step))
            lower = exponential(evaluate(generators, angle - step))
            differentiated = combine((1 / (2 * step), upper), (-1 / (2 * step), lower))
            correction = multiply(exponential(generator, -1), differentiated)
            frozen = conjugate(combine((1, free), (1, perturbation)), generator)
            transformed = combine((1, frozen), (1j * omega, correction))
            wrong_sign = combine((1, frozen), (-1j * omega, correction))
            differential_errors.append(error(transformed, expected))
            wrong_sign_errors.append(error(wrong_sign, expected))
    assert max(exact_errors) < 1e-12
    assert max(differential_errors) < 2e-8
    assert max(wrong_sign_errors) > 1e-3
    print(f"9 homological and exact remainder cases: {max(exact_errors):.3g}, "
          f"{max(differential_errors):.3g}; wrong angular sign {max(wrong_sign_errors):.3g}")


def apply(matrix, vector):
    return tuple(sum(matrix[i][j] * value for j, value in enumerate(vector))
                 for i in range(len(matrix)))


def inner(first, second):
    return sum(a.conjugate() * b for a, b in zip(first, second))


def trajectory(time, action_sign=1):
    omega = 1.2
    theta = 0.37 + omega * time
    g = 0.17 * math.sin(theta)
    first = 0.17 * math.cos(theta)
    second = -0.17 * math.sin(theta)
    swap = ((0, 1), (1, 0))
    unitary = combine((math.cos(g), diagonal((1, 1))), (1j * math.sin(g), swap))
    frequencies = (0.2, 4.7)
    normal = tuple(value * cmath.exp(1j * frequency * time)
                   for value, frequency in zip((0.7 + 0.1j, -0.2 + 0.6j), frequencies))
    rotated = multiply(multiply(unitary, diagonal(frequencies)), adjoint(unitary))
    hamiltonian = combine((1, rotated), (omega * first, swap))
    hamiltonian_theta = combine((1j * first, commute(swap, rotated)), (omega * second, swap))
    state = apply(unitary, normal)
    action = action_sign * first * inner(normal, apply(swap, normal)).real / 2
    return state, action, hamiltonian, hamiltonian_theta


def check_action_lift():
    state_errors, action_errors, wrong_errors = [], [], []
    step = 1e-6
    for index in range(-5, 6):
        time = index / 8
        state, _, hamiltonian, hamiltonian_theta = trajectory(time)
        upper, lower = trajectory(time + step), trajectory(time - step)
        actual_state = tuple((a - b) / (2 * step) for a, b in zip(upper[0], lower[0]))
        expected_state = tuple(1j * value for value in apply(hamiltonian, state))
        state_errors.append(max(abs(a - b) for a, b in zip(actual_state, expected_state)))
        action_rate = (upper[1] - lower[1]) / (2 * step)
        expected_action = inner(state, apply(hamiltonian_theta, state)).real / 2
        action_errors.append(abs(action_rate - expected_action))
        wrong_upper, wrong_lower = trajectory(time + step, -1), trajectory(time - step, -1)
        wrong_errors.append(abs((wrong_upper[1] - wrong_lower[1]) / (2 * step) - expected_action))
    assert max(state_errors) < 2e-8
    assert max(action_errors) < 2e-8
    assert max(wrong_errors) > 1e-2
    print(f"11 joint action-lift cases: state {max(state_errors):.3g}, "
          f"action {max(action_errors):.3g}; wrong action sign {max(wrong_errors):.3g}")


def check_window():
    delta = Fraction(1, 256)
    center = Fraction(3, 2)
    exact_left, exact_right = center - delta / 3, center + delta / 3
    assert exact_right - exact_left == 2 * delta / 3
    assert exact_right - exact_left < 4 * delta / 3
    first, second = center - delta, center + delta
    d1, d2 = 3 * first - Fraction(9, 2), 3 * second - Fraction(9, 2)
    assert (1 / d1 - 1 / d2) / (first - second) == -3 / (d1 * d2)
    print("Exact resonance window and difference across opposite denominator signs")


if __name__ == "__main__":
    check_homological_and_remainder()
    check_action_lift()
    check_window()
