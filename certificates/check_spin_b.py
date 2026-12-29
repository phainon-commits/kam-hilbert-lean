import cmath
import itertools
import math
from fractions import Fraction


I2 = ((1, 0), (0, 1))
SWAP = ((0, 1), (1, 0))
HAD = ((2 ** -0.5, 2 ** -0.5), (2 ** -0.5, -2 ** -0.5))
OMEGA = 1.3
MASS = 2.0
RADIUS = 1.0
AXIAL = 0.2
EPSILON = 0.019
BETA = 2 + math.sqrt(2)
TWIST = -math.sqrt(2) * MASS / 4 + BETA * AXIAL / 4
NU = -4 * TWIST
MASS_RATE = (6 + math.sqrt(2)) * MASS / 4 - math.sqrt(2) * AXIAL / 4
FREQUENCIES = (-2.0, 1.0)
LAMBDA_F = ((FREQUENCIES[0], 0), (0, FREQUENCIES[1]))
FLOQUET_AMPLITUDE = 0.27


def combine(*terms):
    return tuple(tuple(sum(scale * matrix[a][b] for scale, matrix in terms)
                       for b in range(2)) for a in range(2))


def multiply(left, right):
    return tuple(tuple(sum(left[a][j] * right[j][b] for j in range(2))
                       for b in range(2)) for a in range(2))


def adjoint(matrix):
    return tuple(tuple(matrix[b][a].conjugate() for b in range(2))
                 for a in range(2))


def modal_multiply(matrix, rows):
    return tuple(tuple(sum(matrix[k][j] * row[j] for j in range(2))
                       for k in range(2)) for row in rows)


def inner(left, right):
    return sum(u.conjugate() * v for u, v in zip(left, right))


def row_pairing(rows, operator):
    return sum(inner(left, right) for left, right in
               zip(rows, modal_multiply(operator, rows))).real


def max_difference(first, second):
    return max(abs(first[a][b] - second[a][b]) for a in range(2)
               for b in range(2))


def floquet(theta):
    g = FLOQUET_AMPLITUDE * math.sin(theta)
    first = FLOQUET_AMPLITUDE * math.cos(theta)
    second = -FLOQUET_AMPLITUDE * math.sin(theta)
    unitary = combine((math.cos(g), I2), (1j * math.sin(g), SWAP))
    rotated = multiply(multiply(unitary, LAMBDA_F), adjoint(unitary))
    common = combine((1, rotated), (OMEGA * first, SWAP))
    commutator = combine((1, multiply(SWAP, rotated)), (-1, multiply(rotated, SWAP)))
    derivative = combine((1j * first, commutator), (OMEGA * second, SWAP))
    return unitary, common, derivative, first


def spin_frame(theta, alpha, gauge_sign=1):
    phi = alpha - 4 * EPSILON * math.sin(theta) / OMEGA
    a = math.sqrt((RADIUS + AXIAL) / (2 * RADIUS))
    b = math.sqrt((RADIUS - AXIAL) / (2 * RADIUS))
    phase = cmath.exp(1j * phi)
    frame = multiply(HAD, ((a, -b * phase.conjugate()), (b * phase, a)))
    chi = gauge_sign * 2 * EPSILON * math.sin(theta) / OMEGA
    frame = multiply(frame, ((cmath.exp(1j * chi), 0), (0, cmath.exp(-1j * chi))))
    return frame, phi


def normal_rows(psi, relative, overlaps=True):
    plus = math.sqrt((MASS + RADIUS) / 2)
    minus = math.sqrt((MASS - RADIUS) / 2)
    shared = tuple(cmath.exp(1j * phase) for phase in psi)
    relative_factor = cmath.exp(1j * relative)
    if overlaps:
        first = tuple(plus * phase * relative_factor / math.sqrt(2) for phase in shared)
        second = (minus * shared[0] / math.sqrt(2), -minus * shared[1] / math.sqrt(2))
    else:
        first = (plus * shared[0] * relative_factor, 0)
        second = (0, minus * shared[1])
    return first, second


def trajectory(t, gauge_sign=1, action_sign=1, include_spin_action=True):
    theta = 0.37 + OMEGA * t
    alpha = -0.27 + NU * t
    rho_plus, rho_minus = 2 * MASS_RATE + 2 * TWIST, 2 * MASS_RATE - 2 * TWIST
    psi = tuple(addition + (frequency + rho_minus) * t
                for addition, frequency in zip((0.19, -0.26), FREQUENCIES))
    relative = 0.31 + (rho_plus - rho_minus) * t
    normal = normal_rows(psi, relative)
    frame, phi = spin_frame(theta, alpha, gauge_sign)
    unitary, common, common_theta, first = floquet(theta)
    state = modal_multiply(unitary, multiply(frame, normal))
    spin_action = EPSILON * AXIAL * math.cos(theta) / OMEGA
    if not include_spin_action:
        spin_action = 0
    action = spin_action + action_sign * first * row_pairing(normal, SWAP) / 2
    return theta, phi, state, action, common, common_theta


def check_trajectories():
    state_errors, gram_errors, action_errors = [], [], []
    gauge_counterexamples, missing_action_errors, wrong_action_errors = [], [], []
    step = 1e-6
    for index in range(-8, 9):
        t = index / 5
        theta, phi, state, _, common, common_theta = trajectory(t)
        upper, lower = trajectory(t + step), trajectory(t - step)
        actual_speed = combine((1 / (2 * step), upper[2]), (-1 / (2 * step), lower[2]))
        expected_speed = combine(
            (1j, modal_multiply(common, state)),
            (2j * MASS_RATE, state),
            (2j * (TWIST + EPSILON * math.cos(theta)), multiply(SWAP, state)),
        )
        state_errors.append(max_difference(actual_speed, expected_speed))
        first, second = state
        axial = 2 * inner(first, second).real
        contrast = inner(first, first).real - inner(second, second).real
        cross = -2 * inner(first, second).imag
        transverse = math.sqrt(RADIUS ** 2 - AXIAL ** 2)
        gram_errors.append(max(abs(axial - AXIAL), abs(contrast - transverse * math.cos(phi)),
                               abs(cross - transverse * math.sin(phi))))
        actual_action = (upper[3] - lower[3]) / (2 * step)
        expected_action = row_pairing(state, common_theta) / 2 - EPSILON * AXIAL * math.sin(theta)
        action_errors.append(abs(actual_action - expected_action))

        wrong_middle = trajectory(t, gauge_sign=-1)[2]
        wrong_upper = trajectory(t + step, gauge_sign=-1)[2]
        wrong_lower = trajectory(t - step, gauge_sign=-1)[2]
        wrong_velocity = combine((1 / (2 * step), wrong_upper), (-1 / (2 * step), wrong_lower))
        wrong_target = combine(
            (1j, modal_multiply(common, wrong_middle)),
            (2j * MASS_RATE, wrong_middle),
            (2j * (TWIST + EPSILON * math.cos(theta)), multiply(SWAP, wrong_middle)),
        )
        gauge_counterexamples.append(max_difference(wrong_velocity, wrong_target))
        wrong_upper = trajectory(t + step, action_sign=-1)[3]
        wrong_lower = trajectory(t - step, action_sign=-1)[3]
        wrong_action_errors.append(abs((wrong_upper - wrong_lower) / (2 * step) - expected_action))
        missing_upper = trajectory(t + step, include_spin_action=False)[3]
        missing_lower = trajectory(t - step, include_spin_action=False)[3]
        missing_action_errors.append(abs((missing_upper - missing_lower) / (2 * step) - expected_action))
    assert max(state_errors) < 2e-8, max(state_errors)
    assert max(gram_errors) < 2e-13, max(gram_errors)
    assert max(action_errors) < 2e-8, max(action_errors)
    assert max(gauge_counterexamples) > 0.02
    assert max(wrong_action_errors) > 0.1
    assert max(missing_action_errors) > 0.002
    print(f"17 lifted trajectories: state {max(state_errors):.3g}, Gram {max(gram_errors):.3g}, "
          f"action {max(action_errors):.3g}")
    print(f"Wrong gauge sign {max(gauge_counterexamples):.3g}, "
          f"wrong common action sign {max(wrong_action_errors):.3g}, "
          f"omitted spin action {max(missing_action_errors):.3g}")


def check_injectivity_and_average():
    psi, relative = (0.28, -0.39), 0.43
    original = normal_rows((0, 0), 0)
    twisted = normal_rows(psi, relative)
    frame, _ = spin_frame(0.4, -0.8)
    common, _, _, _ = floquet(0.4)
    physical = modal_multiply(common, multiply(frame, twisted))
    recovered = multiply(adjoint(frame), modal_multiply(adjoint(common), physical))
    ratio = (recovered[0][0] / recovered[1][0]) / (original[0][0] / original[1][0])
    assert abs(ratio - cmath.exp(1j * relative)) < 1e-13
    for k in range(2):
        assert abs(recovered[1][k] / original[1][k] - cmath.exp(1j * psi[k])) < 1e-13
    disjoint = normal_rows(psi, relative, overlaps=False)
    redundant = normal_rows((psi[0] - 0.32, psi[1]), relative + 0.32, overlaps=False)
    assert max_difference(disjoint, redundant) < 1e-13

    q = Fraction
    a, b, omega, nu = q(1, 8), q(1, 5), q(5, 4), q(11, 10)
    first, second = q(0), q(0)
    for cosine in (1, 0, -1, 0):
        first += (omega + nu) * b * cosine * a * cosine / 4
        second += (omega + nu) * a * cosine * b * cosine / 4
    assert first == second == (omega + nu) * a * b / 2
    assert first > 0
    print(f"Overlap injection, disjoint phase redundancy, action mean cancellation {first}")


def check_probability_and_energy():
    shell_errors = []
    for t, b in ((0.3, 2.0), (2.2, 0.5), (1.1, 1.1), (1.8, 0.0)):
        count = 4096
        values = []
        for index in range(count):
            value = (index + 0.5) / count
            values.append(2 * value / math.sqrt((t - b) ** 2 + 4 * t * b * value ** 2))
        shell_errors.append(abs(sum(values) / count - 1 / max(t, b)))
    assert max(shell_errors) < 2e-8, max(shell_errors)

    m, r, eps = 2, 1.4, 0.001
    d_star = math.sqrt(2) * m / BETA
    margin = (r - d_star) / 2
    a_star = math.sqrt(r ** 2 - (d_star + margin) ** 2)
    width = math.sqrt(2 * m * a_star * eps / BETA)
    assert width <= margin
    min_energy = math.inf
    for param, angle in itertools.product(range(-9, 10), range(-9, 10)):
        state = d_star + param * width / 10
        phi = math.pi + angle * math.pi / 30
        relative_energy = -BETA * (state - d_star) ** 2 / 2
        relative_energy -= 4 * m * eps * math.sqrt(r * r - state * state) * math.cos(phi)
        min_energy = min(min_energy, relative_energy)
    assert min_energy > m * a_star * eps
    print(f"Four shell integrals: maximum error {max(shell_errors):.3g}; "
          f"361 separating-energy probes: minimum surplus {min_energy:.3g}")


def check_number_field():
    candidates = 0
    for k1, k2, ell in itertools.product(range(-4, 5), repeat=3):
        if not (k1 or k2 or ell):
            continue
        size = abs(k1) + abs(k2) + abs(ell)
        algebraic_norm = (k1 * k1 + 2 * k2 * k2 - 3 * ell * ell) ** 2 - 8 * k1 * k1 * k2 * k2
        assert algebraic_norm != 0
        number = k1 + math.sqrt(2) * k2 + math.sqrt(3) * ell
        assert abs(number) >= 1 / (3 * math.sqrt(3) * size ** 3)
        candidates += 1
    print(f"Biquadratic-field norm certificate probes: {candidates}")


def main():
    check_trajectories()
    check_injectivity_and_average()
    check_probability_and_energy()
    check_number_field()


if __name__ == "__main__":
    main()
