import cmath
import math
from pathlib import Path


IDENTITY = ((1, 0), (0, 1))
D = ((0, 1), (1, 0))
R = ((1, 0), (0, -1))
I = ((0, 1j), (-1j, 0))


def combine(*terms):
    return tuple(tuple(sum(scale * matrix[j][k] for scale, matrix in terms)
                       for k in range(2)) for j in range(2))


def product(left, right):
    return tuple(tuple(sum(left[j][u] * right[u][k] for u in range(2))
                       for k in range(2)) for j in range(2))


def adjoint(matrix):
    return tuple(tuple(matrix[k][j].conjugate() for k in range(2))
                 for j in range(2))


def rotation(axis, angle):
    return combine((math.cos(angle / 2), IDENTITY),
                   (1j * math.sin(angle / 2), axis))


def move(row, axis, angle, rate):
    unitary = rotation(axis, angle)
    return combine((1, product(product(adjoint(unitary), row), unitary)),
                   (-rate, axis))


def error(first, second):
    return max(abs(first[j][k] - second[j][k]) for j in range(2)
               for k in range(2))


def inner(left, right):
    return sum(a.conjugate() * b for a, b in zip(left, right))


def act(matrix, state):
    return tuple(sum(matrix[j][k] * state[k] for k in range(2))
                 for j in range(2))


def liouville(state, delta):
    return -inner(state, delta).imag / 2


def test_actions():
    x = (0.7 + 0.2j, -0.1 + 0.8j)
    dx = (0.3 - 0.2j, 0.4 + 0.5j)
    v, dv, m, theta_velocity = 0.32, -0.17, 0.9, -0.8
    tau, dtau = v / (4 * m), dv / (4 * m)
    step = 1e-6
    errors = []
    for axis in (D, R, I):
        def evaluate(s):
            state = tuple(value + s * diff for value, diff in zip(x, dx))
            mass = inner(state, state).real
            moment = inner(state, act(axis, state)).real
            flow_time = tau + s * dtau * theta_velocity
            phase = cmath.exp(2j * flow_time * moment)
            transformed = tuple(phase * value for value in
                                act(rotation(axis, 4 * flow_time * mass), state))
            return transformed, flow_time * mass * moment, mass * moment

        central, _, generated = evaluate(0)
        plus, primitive_plus, _ = evaluate(step)
        minus, primitive_minus, _ = evaluate(-step)
        transformed_dx = tuple((a - b) / (2 * step) for a, b in zip(plus, minus))
        primitive_rate = (primitive_plus - primitive_minus) / (2 * step)
        lifted = liouville(central, transformed_dx) + generated * dtau * theta_velocity
        errors.append(abs(lifted - liouville(x, dx) + primitive_rate))
    return max(errors)


def test_rows():
    errors = []
    for index in range(1, 25):
        p, q, t = (0.07 * math.sin(index * factor) for factor in (1, 2, 3))
        a, b, c = (0.19 * math.cos(index * factor) for factor in (2, 3, 5))
        delta = 0.5 + index / 50
        row = combine((p - delta, D), (q, R), (t, I))
        row = move(row, I, b, t + delta * a)
        row = move(row, R, a, q - delta * b)
        row = move(row, D, c, p)
        bump = (p - delta) * (math.cos(b) - 1) - q * math.sin(b)
        axis = (p - delta) * (math.cos(a) - 1) + bump * math.cos(a) - delta * a * math.sin(a)
        radial = p * math.sin(b) - delta * (math.sin(b) - b) + q * (math.cos(b) - 1)
        cross = delta * (math.sin(a) - a) - p * math.sin(a)
        cross -= bump * math.sin(a) + delta * a * (math.cos(a) - 1)
        transverse = cmath.exp(1j * c) * complex(radial, cross)
        expected = combine((axis - delta, D), (transverse.real, R), (transverse.imag, I))
        errors.append(error(row, expected))
    return max(errors)


def test_source_frames():
    fixed = 1 / math.sqrt(2)
    had = ((fixed, fixed), (fixed, -fixed))
    basis = ((fixed, 1j * fixed), (-1j * fixed, -fixed))
    return max(error(product(product(had, R), had), D),
               error(product(product(basis, R), basis), I),
               error(product(D, R), combine((1j, I))))


def main():
    source_error = test_source_frames()
    row_error = test_rows()
    action_error = test_actions()
    assert source_error < 1e-14, source_error
    assert row_error < 1e-14, row_error
    assert action_error < 1e-8, action_error
    directory = Path(__file__).resolve().parents[1] / "notes"
    proof_names = ("01-matrix-reduction.md", "02-flow-and-tori.md",
                   "03-nonlinear-lift.md", "04-iteration-bounds.md")
    for name in proof_names:
        contents = (directory / name).read_text(encoding="utf-8")
        assert contents.count("$$") >= 2 and contents.count("$$") % 2 == 0, name
    print(f"Source-frame checks 3/3, maximum error {source_error:.3g}")
    print(f"Matrix-row checks 24/24, maximum error {row_error:.3g}")
    print(f"Action-lift finite-difference checks 3/3, maximum error {action_error:.3g}")
    print(f"Balanced display delimiters {len(proof_names)}/{len(proof_names)}")


if __name__ == "__main__":
    main()
