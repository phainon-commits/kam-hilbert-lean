"""Independent 2x2 matrix re-expansion of the exact Fourier-Taylor certificates."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
from time import perf_counter


ROOT = Path(__file__).resolve().parent
Z = (F(0),) * 4
C0 = (0, 0, 0)
ONE = (F(1), F(0), F(0), F(0))
MINUS_ONE = (-F(1), F(0), F(0), F(0))
I = (F(0), F(0), F(1), F(0))
MINUS_I = (F(0), F(0), -F(1), F(0))
RADIUS = F(1, 25)
RADII = (RADIUS, F(1, 10))
WIDTHS = (F(11, 10), F(6, 5))
COMPONENTS = ("w", "u_D", "u_R", "u_I")
NORM_COMPONENTS = ("w_minus_one", *COMPONENTS[1:])
RESIDUAL = ("scalar", "D", "R", "I")


class InvalidCertificate(ValueError):
    pass


def require(condition, error):
    if not condition:
        raise InvalidCertificate(error)


def field_product(left, right):
    """Basis order 1, sqrt(2), i, i sqrt(2); repeated basis factors reduce."""
    result = list(Z)
    for i, v in enumerate(left):
        if v:
            for j, w in enumerate(right):
                if w:
                    factor = (2 if i & j & 1 else 1) * (-1 if i & j & 2 else 1)
                    result[i ^ j] += factor * v * w
    return tuple(result)


def scale_field(coefficient, factor):
    return tuple(value * factor for value in coefficient)


def insert(poly, index, value):
    current = poly.get(index, Z)
    new = tuple(a + b for a, b in zip(current, value))
    if any(new):
        poly[index] = new
    elif index in poly:
        del poly[index]


def add(*parts):
    result = {}
    for part in parts:
        for key, value in part.items():
            insert(result, key, value)
    return result


def factor(poly, multiplier=ONE, scalar=F(1)):
    return {key: scale_field(field_product(value, multiplier), scalar)
            for key, value in poly.items() if scalar and any(multiplier)}


def convolution(left, right):
    result = {}
    for (n, a, b), coefficient in left.items():
        for (m, c, d), other in right.items():
            insert(result, (n + m, a + c, b + d), field_product(coefficient, other))
    return result


def matrix_product(left, right):
    l00, l01, l10, l11 = left
    r00, r01, r10, r11 = right
    return (
        add(convolution(l00, r00), convolution(l01, r10)),
        add(convolution(l00, r01), convolution(l01, r11)),
        add(convolution(l10, r00), convolution(l11, r10)),
        add(convolution(l10, r01), convolution(l11, r11)),
    )


def angular_derivative(poly):
    result = {}
    for (n, a, b), coefficient in poly.items():
        derivative = field_product(coefficient, (F(0), F(0), F(a), F(b)))
        if any(derivative):
            result[n, a, b] = derivative
    return result


def load_rows(rows, imaginary, max_order):
    result = {}
    for n, a, b, r, s in rows:
        require(type(n) is type(a) is type(b) is int, "noninteger Fourier-Taylor row")
        require(0 <= n <= max_order and max(abs(a), abs(b)) <= n, "row outside declared support")
        require((n - a) % 2 == (n - b) % 2 == 0, "wrong lattice parity")
        coefficient = F(r), F(s)
        require(any(coefficient), "explicit zero coefficient")
        key = n, a, b
        require(key not in result, "duplicated coefficient row")
        result[key] = (F(0), F(0), *coefficient) if imaginary else (*coefficient, F(0), F(0))
    for (n, a, b), (r, s, t, u) in result.items():
        require(result.get((n, -a, -b)) == (r, s, -t, -u), "lost real Fourier symmetry")
    return result


def construct_residual(n, kappa, u):
    w, d, r, t = u
    # Matrix entries are reconstructed directly from the three specified Pauli matrices.
    id_angle = factor(r, I)
    off_angle = factor(d, I)
    frame = (add(w, id_angle), add(off_angle, factor(t, MINUS_ONE)),
             add(off_angle, t), add(w, factor(id_angle, MINUS_ONE)))
    # Base v0=(-1/2,0,0), G=(kappa,sqrt(2)*x*f-2*sqrt(2)*x*f*kappa,0).
    drive1 = {C0: (-F(1, 2), F(0), F(0), F(0))}
    drive1.update(kappa)
    wf = {(1, a, b): (F(0), F(1, 4), F(0), F(0))
          for a in (-1, 1) for b in (-1, 1)}
    drive2 = add(wf, factor(convolution(wf, kappa), scalar=F(-2)))
    diag = factor(drive2, I, F(1, 2))
    off = factor(drive1, I, F(1, 2))
    coefficient = (diag, off, off, factor(diag, MINUS_ONE))
    base_off = {C0: (F(0), F(0), -F(1, 4), F(0))}
    base_coefficient = ({}, base_off, base_off, {})
    left = matrix_product(coefficient, frame)
    right = matrix_product(frame, base_coefficient)
    full = tuple(add(angular_derivative(ent), factor(l, MINUS_ONE), r)
                 for ent, l, r in zip(frame, left, right))
    for component in full:
        require(not any(k[0] <= n for k in component), "matrix equation fails at or below order N")
        require(all(k[0] <= 2 * n + 1 for k in component), "residual beyond degree 2N+1")
    e00, e01, e10, e11 = full
    scalar = factor(add(e00, e11), scalar=F(1, 2))
    d = factor(add(e01, e10), MINUS_I, F(1, 2))
    r = factor(add(e00, factor(e11, MINUS_ONE)), MINUS_I, F(1, 2))
    t = factor(add(e10, factor(e01, MINUS_ONE)), scalar=F(1, 2))
    require(not any(a == b == 0 for _, a, b in scalar), "residual has a scalar mean")
    return scalar, d, r, t


def nonnegative(a, b):
    if a >= 0:
        return b >= 0 or a * a >= 2 * b * b
    return b > 0 and 2 * b * b >= a * a


def exact_weighted(poly, width, radius):
    rational, radical = F(0), F(0)
    for (n, a, b), (real, sqrt, imaginary, sqrt_imaginary) in poly.items():
        require((real == sqrt == 0) or (imaginary == sqrt_imaginary == 0),
                "expected a single complex axis for an exact absolute value")
        field_a, field_b = real + imaginary, sqrt + sqrt_imaginary
        weight = radius**n * width ** (abs(a) + abs(b))
        if not nonnegative(field_a, field_b):
            weight = -weight
        rational += field_a * weight
        radical += field_b * weight
    return rational, radical


def verify_upper(poly, width, radius, bound, digits):
    a, b = exact_weighted(poly, width, radius)
    bound = F(bound)
    require(nonnegative(bound - a, -b), "claimed rational bound is below the exact norm")
    quantum = F(1, digits)
    require(not nonnegative(bound - a - quantum, -b), "claimed bound exceeds the next grid point")


def verify(data, expected_radius=RADIUS):
    n = data["n"]
    radius = F(data["radius"])
    require(type(n) is int and n in range(2, 11, 2) and radius in RADII and radius == expected_radius,
            "wrong problem parameters")
    require(data["rounding_scale"] == 10**28, "wrong rounding scale")
    require(data["coefficient_coordinates"] == {
        "U": ["real", "imaginary", "imaginary", "real"],
        "residual": ["imaginary", "real", "real", "imaginary"],
    }, "wrong coordinate convention")
    kappa = {}
    require(len(data["kappa"]) == n + 1, "missing kappa coefficients")
    for j, (a, b) in enumerate(data["kappa"]):
        value = F(a), F(b), F(0), F(0)
        if any(value):
            require(j > 0 and j % 2 == 0, "kappa parity violated")
            kappa[j, 0, 0] = value
    require(kappa.get((2, 0, 0)) == (F(11, 14), F(0), F(0), F(0)), "wrong kappa_2")
    u = [load_rows(data["U"][component], j in (1, 2), n)
         for j, component in enumerate(COMPONENTS)]
    require(u[0].get(C0) == ONE, "wrong initial scalar")
    require(not any(key[0] == 0 for part in u[1:] for key in part), "nonzero initial vector")
    for j, part in enumerate(u):
        for order, a, b in part:
            require(order % 2 == (0 if j < 2 else 1), "wrong x-parity")
            if order > 0 and j < 2:
                require((a, b) != (0, 0), "nonzero fixed gauge mean")
    computed = construct_residual(n, kappa, u)
    supplied = tuple(load_rows(data["residual"][component], j in (0, 3), 2 * n + 1)
                     for j, component in enumerate(RESIDUAL))
    require(computed == supplied, "full residual coefficient mismatch")
    u[0] = add(u[0], {C0: MINUS_ONE})
    verify_upper(kappa, F(1), radius, data["kappa_upper"], data["rounding_scale"])
    require(set(data["norm_upper"]) == {str(width) for width in WIDTHS}, "wrong bandwidth data")
    for width in WIDTHS:
        result = data["norm_upper"][str(width)]
        for component, poly in zip(NORM_COMPONENTS, u):
            verify_upper(poly, width, radius, result["U"][component], data["rounding_scale"])
        for component, poly in zip(RESIDUAL, computed):
            verify_upper(poly, width, radius, result["residual"][component], data["rounding_scale"])
    return {"u_rows": sum(map(len, u)), "tail_rows": sum(map(len, computed)),
            "largest_tail_degree": max(key[0] for part in computed for key in part)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, choices=range(2, 11, 2))
    parser.add_argument("--radius", type=F, choices=RADII, default=RADIUS)
    args = parser.parse_args()
    begin = perf_counter()
    suffix = "" if args.radius == RADIUS else f"-r{args.radius.numerator}_{args.radius.denominator}"
    path = ROOT / f"order{args.order:02d}{suffix}.json"
    require(path.stat().st_size <= 8 * 1024 * 1024, "unexpected certificate size")
    data = json.loads(path.read_bytes())
    require(data["n"] == args.order, "certificate order disagrees with filename")
    result = verify(data, expected_radius=args.radius)
    print(f"verified N={args.order}, {result}, elapsed {perf_counter()-begin:.3f}s")


if __name__ == "__main__":
    main()

