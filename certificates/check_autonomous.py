"""Finite probes for the autonomous coupling, Berry term, and Toeplitz signs."""

import cmath
import math
from fractions import Fraction


SD = ((0, 1), (1, 0))
SR = ((1, 0), (0, -1))
HAD = ((2 ** -0.5, 2 ** -0.5), (2 ** -0.5, -2 ** -0.5))
MASS, RADIUS = 1.8, 1.1
BETA = 2 + math.sqrt(2)
EPSILON, W_QUADRATIC, P_COEFFICIENT = 0.11, 0.17, 0.29
LAMBDA = (0.63, -0.87)


def inner(left, right):
    return sum(a.conjugate() * b for a, b in zip(left, right))


def matrix_sum(*terms):
    n, m = len(terms[0][1]), len(terms[0][1][0])
    return tuple(tuple(sum(scale * matrix[i][j] for scale, matrix in terms)
                       for j in range(m)) for i in range(n))


def product(left, right):
    return tuple(tuple(sum(a * b for a, b in zip(row, column))
                       for column in zip(*right)) for row in left)


def adjoint(matrix):
    return tuple(tuple(value.conjugate() for value in column) for column in zip(*matrix))


def diagonal(values):
    return tuple(tuple(value if i == j else 0 for j in range(len(values)))
                 for i, value in enumerate(values))


def commutator(left, right):
    return matrix_sum((1, product(left, right)), (-1, product(right, left)))


def matrix_error(first, second):
    return max(abs(a - b) for rows in zip(first, second) for a, b in zip(*rows))


def mode_action(operator, rows):
    return tuple(tuple(sum(operator[k][j] * row[j] for j in range(len(row)))
                       for k in range(len(row))) for row in rows)


def gram(rows):
    first, second = rows
    left, right = inner(first, first).real, inner(second, second).real
    overlap = inner(first, second)
    return left + right, 2 * overlap.real, left - right, -2 * overlap.imag


def gram_rate(rows, derivative):
    first, second = rows
    d_first, d_second = derivative
    left, right = 2 * inner(first, d_first).real, 2 * inner(second, d_second).real
    overlap = inner(d_first, second) + inner(first, d_second)
    return left + right, 2 * overlap.real, left - right, -2 * overlap.imag


def frame(axial, phase):
    a = math.sqrt((RADIUS + axial) / (2 * RADIUS))
    b = math.sqrt((RADIUS - axial) / (2 * RADIUS))
    exp_phase = cmath.exp(1j * phase)
    return product(HAD, ((a, -b * exp_phase.conjugate()), (b * exp_phase, a)))


def perturbation(z):
    return P_COEFFICIENT * (z[0] ** 2 * z[2].conjugate() ** 2).real


def oscillator_gradient(z):
    first, _, third = z
    return (2 * P_COEFFICIENT * first.conjugate() * third**2, 0,
            2 * P_COEFFICIENT * third.conjugate() * first**2)


def energy(z, rows):
    mass, axial, radial, _ = gram(rows)
    phases = tuple(cmath.phase(value) for value in z)
    acts = tuple(abs(value)**2 / 2 for value in z)
    wave = math.cos(phases[0]) * math.cos(phases[1])
    return (sum(j**2 * act + act**2 / 2 for j, act in enumerate(acts, 1))
            + sum(inner(row, mode).real for row, mode in
                  zip(rows, mode_action(diagonal(LAMBDA), rows))) / 2
            + W_QUADRATIC * mass**2 - math.sqrt(2) * mass * axial / 4
            + BETA * axial**2 / 8 + EPSILON * (perturbation(z) + mass * radial * wave))


def reduced_energy(actions, phases):
    central, *osc_actions = actions
    spin, *osc_phases = phases
    axial = -4 * central
    transverse = math.sqrt(RADIUS**2 - axial**2)
    zs = tuple(math.sqrt(2 * act) * cmath.exp(1j * phase)
               for act, phase in zip(osc_actions, osc_phases))
    return (math.sqrt(2) * MASS * central + 2 * BETA * central**2
            + sum(j**2 * act + act**2 / 2 for j, act in enumerate(osc_actions, 1))
            + EPSILON * (perturbation(zs) + MASS * transverse * math.cos(spin)
                         * math.cos(osc_phases[0]) * math.cos(osc_phases[1])))


def shift(values, index, amount):
    return tuple(value + (amount if k == index else 0) for k, value in enumerate(values))


def velocities(z, x, coupling=True):
    mass, axial, radial, _ = gram(x)
    actions = tuple(abs(value)**2 / 2 for value in z)
    phi = tuple(cmath.phase(value) for value in z)
    f = math.cos(phi[0]) * math.cos(phi[1])
    df = (-math.sin(phi[0]) * math.cos(phi[1]),
          -math.cos(phi[0]) * math.sin(phi[1]), 0)
    eps = EPSILON if coupling else 0
    dz = tuple(1j * ((index**2 + act) * value + EPSILON * extra
                    + eps * mass * radial * derivative * 1j * value / abs(value)**2)
               for index, (value, act, extra, derivative) in
               enumerate(zip(z, actions, oscillator_gradient(z), df), 1))
    mass_partial = 2 * W_QUADRATIC * mass - math.sqrt(2) * axial / 4 + eps * radial * f
    axial_partial = -math.sqrt(2) * mass / 4 + BETA * axial / 4
    radial_partial = eps * mass * f
    g = matrix_sum((2j * mass_partial, diagonal((1, 1))), (2j * axial_partial, SD),
                   (2j * radial_partial, SR))
    dx = matrix_sum((1j, mode_action(diagonal(LAMBDA), x)), (1, product(g, x)))
    return dz, dx, g


def check_force_and_reduction():
    step = 1e-6
    state_errors, reduced_errors, frame_errors = [], [], []
    for sample in range(1, 8):
        axial = -0.45 + 0.14 * sample
        phi0 = 0.27 + 0.11 * sample
        phi = (0.36 + 0.04 * sample, -0.88 + 0.03 * sample, 1.12 - 0.05 * sample)
        actions = (0.42 + 0.02 * sample, 0.28, 0.17 + 0.02 * sample)
        z = tuple(math.sqrt(2 * action) * cmath.exp(1j * phase)
                  for action, phase in zip(actions, phi))
        normal = diagonal((math.sqrt((MASS + RADIUS) / 2),
                           math.sqrt((MASS - RADIUS) / 2)))
        x = product(frame(axial, phi0), normal)
        dz, dx, g = velocities(z, x)
        dz_flat = dz + dx[0] + dx[1]
        physical = z + x[0] + x[1]
        for j in range(len(physical)):
            df = []
            for unit in (1, 1j):
                high, low = shift(physical, j, step * unit), shift(physical, j, -step * unit)
                df.append((energy(high[:3], (high[3:5], high[5:]))
                           - energy(low[:3], (low[3:5], low[5:]))) / (2 * step))
            state_errors.append(abs(dz_flat[j] - 1j * complex(*df)))

        dmass, d_axial, d_radial, d_cross = gram_rate(x, dx)
        _, _, radial, cross = gram(x)
        d_spin_angle = (radial * d_cross - cross * d_radial) / (RADIUS**2 - axial**2)
        actual_action_rates = (-d_axial / 4,) + tuple((p.conjugate() * dp).real for p, dp in zip(z, dz))
        actual_phase_rates = (d_spin_angle,) + tuple((p.conjugate() * dp).imag / abs(p)**2
                                                     for p, dp in zip(z, dz))
        reduced_actions, reduced_phases = (-axial / 4,) + actions, (phi0,) + phi
        for j in range(4):
            delta_action = (reduced_energy(shift(reduced_actions, j, step), reduced_phases)
                            - reduced_energy(shift(reduced_actions, j, -step), reduced_phases)) / (2 * step)
            delta_phase = (reduced_energy(reduced_actions, shift(reduced_phases, j, step))
                           - reduced_energy(reduced_actions, shift(reduced_phases, j, -step))) / (2 * step)
            reduced_errors.extend((abs(actual_phase_rates[j] - delta_action),
                                   abs(actual_action_rates[j] + delta_phase)))
        assert abs(dmass) < 1e-13
        no_feedback_dz, _, _ = velocities(z, x, coupling=False)
        actual_feedback = (z[0].conjugate() * (dz[0] - no_feedback_dz[0])).real
        target_feedback = EPSILON * MASS * radial * math.sin(phi[0]) * math.cos(phi[1])
        assert abs(actual_feedback - target_feedback) < 1e-13
        assert abs(actual_feedback) > 1e-3
        assert abs(d_axial + 4 * EPSILON * MASS * cross * math.cos(phi[0]) * math.cos(phi[1])) < 1e-13
        assert abs(d_axial) > 1e-3

        tf = frame(axial, phi0)
        upper = frame(axial + step * d_axial, phi0 + step * d_spin_angle)
        lower = frame(axial - step * d_axial, phi0 - step * d_spin_angle)
        derivative = matrix_sum((1 / (2 * step), upper), (-1 / (2 * step), lower))
        effective = product(adjoint(tf), matrix_sum((1, product(g, tf)), (-1, derivative)))
        frame_errors.extend((abs(effective[0][1]), abs(effective[1][0])))
    assert max(state_errors) < 2e-7, max(state_errors)
    assert max(reduced_errors) < 2e-7, max(reduced_errors)
    assert max(frame_errors) < 2e-8, max(frame_errors)
    print(f"7 multi-angle cases: Cartesian {max(state_errors):.3g}, "
          f"reduced {max(reduced_errors):.3g}, rotating-frame off-diagonal {max(frame_errors):.3g}")


def check_berry():
    step = 1e-6
    axial, spin_phase = 0.17, 0.73
    axial_rate, spin_rate = 0.21, -0.47
    chi = (0.22, -0.38)
    winding_rates = (0.19, 0.31)
    phase_rates = (-0.17, 0.41)
    masses = ((MASS + RADIUS) / 2, (MASS - RADIUS) / 2)
    normal = diagonal(tuple(math.sqrt(mass) for mass in masses))

    def path(time):
        channels = diagonal(tuple(cmath.exp(1j * (value + time * rate))
                                  for value, rate in zip(chi, winding_rates)))
        spaces = diagonal(tuple(cmath.exp(1j * time * rate) for rate in phase_rates))
        tf = frame(axial + time * axial_rate, spin_phase + time * spin_rate)
        return product(product(tf, channels), product(normal, spaces))

    center = path(0)
    derivative = matrix_sum((1 / (2 * step), path(step)), (-1 / (2 * step), path(-step)))
    actual = -sum(inner(a, b).imag for a, b in zip(center, derivative)) / 2
    expected = -(RADIUS / 4 - axial / 4) * spin_rate
    expected -= sum(mass * (a + b) for mass, a, b in zip(masses, winding_rates, phase_rates)) / 2
    assert abs(expected - actual) < 1e-9
    print(f"Berry connection with both row and spatial phases: error {abs(expected - actual):.3g}")


def check_pole_and_tail():
    q = Fraction
    radius, gamma = q(7, 5), q(1, 800)
    center, neighbor = radius / 4 - 2 * gamma, radius / 4 - 3 * gamma
    lower = radius - 4 * center
    assert lower == 8 * gamma
    assert (4 * gamma / lower) * q(3, 8) == q(3, 16)
    slope = abs(4 * gamma / lower - 4 * gamma / (radius - 4 * neighbor)) / (center - neighbor)
    assert gamma * slope <= q(1, 4)
    for n in (2, 7, 14, 31):
        z_graph_tail = q(33, 8) * sum(q(1, j**4) for j in range(n + 1, 4 * n + 1))
        assert z_graph_tail <= q(33, 24 * n**3)
        x_hilbert_tail = sum(q(1, j**4) for j in range(n + 1, 4 * n + 1))
        x_graph_tail = sum(j**4 * q(1, j**4) for j in range(n + 1, 4 * n + 1))
        assert x_hilbert_tail < q(1, 3 * n**3) and x_graph_tail == 3 * n
    print("Exact pole and oscillator-strong / channel-mild tail probes")


def check_toeplitz():
    n, alpha, eps = 9, 1.34, 0.1
    c = {1: 0.83 + 0.12j, 2: -0.27 + 0.24j}
    c.update({-k: value.conjugate() for k, value in tuple(c.items())})
    q = {k: -value / (2j * alpha * k) for k, value in c.items()}
    j_operator = diagonal(tuple(range(n)))
    tc = tuple(tuple(c.get(i - j, 0) for j in range(n)) for i in range(n))
    tq = tuple(tuple(q.get(i - j, 0) for j in range(n)) for i in range(n))
    v = matrix_sum((0.5, product(j_operator, tc)), (0.5, product(tc, j_operator)))
    x = matrix_sum((1j * eps, tq),)
    d2 = diagonal(tuple(alpha * j * j for j in range(n)))
    assert matrix_error(commutator(d2, x), matrix_sum((-eps, v),)) < 1e-12
    boundary = commutator(tc, tq)
    for i in range(n - 2):
        for j in range(n - 2):
            expected = sum(q.get(i - k, 0) * c.get(k - j, 0)
                           - c.get(i - k, 0) * q.get(k - j, 0)
                           for k in range(-4, 0))
            assert abs(boundary[i][j] - expected) < 1e-13
    print("Toeplitz leading cancellation and half-axis boundary signs")


if __name__ == "__main__":
    check_force_and_reduction()
    check_berry()
    check_pole_and_tail()
    check_toeplitz()
