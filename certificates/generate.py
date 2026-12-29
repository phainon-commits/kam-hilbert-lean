"""Lightweight exact Fourier-Taylor certificate for the double-frequency v40 example."""
import argparse
from dataclasses import dataclass
from fractions import Fraction as F
import json
from math import isqrt
from pathlib import Path
from time import perf_counter


@dataclass(frozen=True, slots=True)
class Surd:
    a: F = F(0)
    b: F = F(0)

    def __bool__(self):
        return bool(self.a or self.b)

    def __add__(self, y):
        return Surd(self.a + y.a, self.b + y.b)

    def __sub__(self, y):
        return Surd(self.a - y.a, self.b - y.b)

    def __neg__(self):
        return Surd(-self.a, -self.b)

    def __mul__(self, y):
        if not self.b:
            return y.scale(self.a)
        if not y.b:
            return self.scale(y.a)
        return Surd(self.a * y.a + 2 * self.b * y.b, self.a * y.b + self.b * y.a)

    def __truediv__(self, y):
        denominator = y.a * y.a - 2 * y.b * y.b
        return (self * Surd(y.a, -y.b)).scale(1 / denominator)

    def scale(self, q):
        return Surd(self.a * q, self.b * q)

    def sign(self):
        if self.a >= 0 and self.b >= 0:
            return int(bool(self))
        if self.a <= 0 and self.b <= 0:
            return -1
        return (1 if self.a > 0 else -1) * (1 if self.a * self.a > 2 * self.b * self.b else -1)

    def __abs__(self):
        return self if self.sign() >= 0 else -self

    def data(self):
        return [str(self.a), str(self.b)]


Z = Surd()
ONE = Surd(F(1))
SQRT2 = Surd(F(0), F(1))
DELTA = Surd(F(1, 2))
HALF = F(1, 2)
ZERO_MODE = 0, 0
F_MODES = ((-1, -1), (-1, 1), (1, -1), (1, 1))
COMPONENTS = ("w_minus_one", "u_D", "u_R", "u_I")
COEFFICIENTS = ("w", "u_D", "u_R", "u_I")
RESIDUAL = ("scalar", "D", "R", "I")
ROOT = Path(__file__).resolve().parent
RADIUS = F(1, 25)
RADII = (RADIUS, F(1, 10))
WIDTHS = (F(11, 10), F(6, 5))
ROUND_SCALE = 10**28
SQRT_SCALE = 10**96
SQRT_LOW = F(isqrt(2 * SQRT_SCALE**2), SQRT_SCALE)
SQRT_HIGH = SQRT_LOW + F(1, SQRT_SCALE)


def add_at(target, key, value):
    if value:
        combined = target.get(key, Z) + value
        if combined:
            target[key] = combined
        else:
            del target[key]


def along(target, scalar, field, f_factor=False):
    """Add a constant or a multiple of f times one Fourier field."""
    if not scalar or not field:
        return
    if f_factor:
        scalar = scalar.scale(F(1, 4))
        for (a, b), value in field.items():
            term = scalar * value
            for c, d in F_MODES:
                add_at(target, (a + c, b + d), term)
    else:
        for key, value in field.items():
            add_at(target, key, scalar * value)


def minus_into(target, source):
    for key, value in source.items():
        add_at(target, key, -value)


def frequency(key):
    return Surd(F(key[0]), F(key[1]))


def g2(kappa, order):
    if order == 1:
        return SQRT2
    index = order - 1
    return (SQRT2 * kappa[index]).scale(F(-2)) if index < len(kappa) else Z


def right_sides(kappa, fields, order):
    """Twice the projected RHS, before inserting kappa[order] if unknown."""
    w, d, r, s = fields
    scalar, axis, transverse, third = {}, {}, {}, {}
    for j in range(max(1, order - len(w) + 1), min(order, len(kappa)) + 1):
        i = order - j
        axial = kappa[j] if j < len(kappa) else Z
        transverse_f = g2(kappa, j)
        along(scalar, -axial, d[i])
        along(scalar, -transverse_f, r[i], f_factor=True)
        along(axis, axial, w[i])
        along(axis, -transverse_f, s[i], f_factor=True)
        along(transverse, transverse_f, w[i], f_factor=True)
        along(transverse, axial, s[i])
        along(third, -axial, r[i])
        along(third, transverse_f, d[i], f_factor=True)
    return scalar, axis, transverse, third


def build(order):
    w, d, r, s = ([{ZERO_MODE: ONE}], [{}], [{}], [{}])
    fields = (w, d, r, s)
    kappa = [Z]
    for n in range(1, order + 1):
        scalar, axis, transverse, third = right_sides(kappa, fields, n)
        if ZERO_MODE in scalar:
            raise ArithmeticError(f"scalar mean obstruction at order {n}: {scalar[ZERO_MODE]}")
        kappa.append(-axis.pop(ZERO_MODE, Z))
        w.append({k: v.scale(HALF) / frequency(k) for k, v in scalar.items()})
        d.append({k: -v.scale(HALF) / frequency(k) for k, v in axis.items()})
        next_r, next_s = {}, {}
        for k in transverse.keys() | third.keys():
            nu = frequency(k)
            divisor = DELTA * DELTA - nu * nu
            a = transverse.get(k, Z).scale(HALF)
            b = third.get(k, Z).scale(HALF)
            add_at(next_r, k, (nu * a - DELTA * b) / divisor)
            add_at(next_s, k, (DELTA * a - nu * b) / divisor)
        r.append(next_r)
        s.append(next_s)
    return kappa, fields


def residual(kappa, fields, order):
    """Coefficients of the complete derivative-minus-RHS polynomial."""
    w, d, r, s = fields
    out = [[], [], [], []]
    for n in range(2 * order + 2):
        terms = [{k: -v.scale(HALF) for k, v in component.items()}
                 for component in right_sides(kappa, fields, n)]
        if n <= order:
            for k, value in w[n].items():
                add_at(terms[0], k, frequency(k) * value)
            for k, value in d[n].items():
                add_at(terms[1], k, -frequency(k) * value)
            for k, value in r[n].items():
                add_at(terms[2], k, -frequency(k) * value)
                add_at(terms[3], k, -DELTA * value)
            for k, value in s[n].items():
                add_at(terms[2], k, DELTA * value)
                add_at(terms[3], k, frequency(k) * value)
        for table, item in zip(out, terms):
            table.append(item)
    if any(part[n] for part in out for n in range(order + 1)):
        raise ArithmeticError("the residual has a term at or below the chosen order")
    return out


def weighted_exact(poly, width, radius, ignore_constant=False):
    total = Z
    for n, field in enumerate(poly):
        if n == 0 and ignore_constant:
            continue
        x_weight = radius**n
        for (a, b), coefficient in field.items():
            weight = x_weight * width ** (abs(a) + abs(b))
            total = total + abs(coefficient).scale(weight)
    return total


def rational_ceiling(value):
    upper = value.a + value.b * (SQRT_HIGH if value.b >= 0 else SQRT_LOW)
    scaled = upper * ROUND_SCALE
    integer = -((-scaled.numerator) // scaled.denominator)
    return F(integer, ROUND_SCALE)


def serialize(fields):
    return [
        [[n, a, b, *value.data()] for n, field in enumerate(component)
         for (a, b), value in sorted(field.items())]
        for component in fields
    ]


def form_certificate(n, radius=RADIUS):
    if type(n) is not int or n not in range(2, 11, 2) or radius not in RADII:
        raise ValueError("select an even order from 2 through 10 and a supported radius")
    kappa, fields = build(n)
    tails = residual(kappa, fields, n)
    norms = {}
    kappa_norm = rational_ceiling(sum_surd(abs(q).scale(radius**degree)
                                          for degree, q in enumerate(kappa)))
    for width in WIDTHS:
        norms[str(width)] = {
            "U": {name: str(rational_ceiling(weighted_exact(part, width, radius, index == 0)))
                  for index, (name, part) in enumerate(zip(COMPONENTS, fields))},
            "residual": {name: str(rational_ceiling(weighted_exact(part, width, radius)))
                         for name, part in zip(RESIDUAL, tails)},
        }
    return {
        "n": n, "radius": str(radius), "rounding_scale": ROUND_SCALE,
        "kappa": [value.data() for value in kappa],
        "coefficient_coordinates": {
            "U": ["real", "imaginary", "imaginary", "real"],
            "residual": ["imaginary", "real", "real", "imaginary"],
        },
        "U": dict(zip(COEFFICIENTS, serialize(fields))),
        "residual": dict(zip(RESIDUAL, serialize(tails))),
        "kappa_upper": str(kappa_norm), "norm_upper": norms,
    }


def sum_surd(items):
    total = Z
    for value in items:
        total = total + value
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, choices=range(2, 11, 2))
    parser.add_argument("--radius", type=F, choices=RADII, default=RADIUS)
    args = parser.parse_args()
    start = perf_counter()
    data = form_certificate(args.order, args.radius)
    suffix = "" if args.radius == RADIUS else f"-r{args.radius.numerator}_{args.radius.denominator}"
    path = ROOT / f"order{args.order:02d}{suffix}.json"
    path.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n", encoding="utf-8")
    print(f"N={args.order}, kappa_2={data['kappa'][2]}, {path.stat().st_size} bytes")
    for width, values in data["norm_upper"].items():
        print(f"exp(rho)={width}")
        for family, family_values in values.items():
            print(f"  {family}:", ", ".join(
                f"{name}={float(F(value)):.12g}" for name, value in family_values.items()
            ))
    print(f"  |kappa|={float(F(data['kappa_upper'])):.12g}; elapsed {perf_counter()-start:.3f}s")


if __name__ == "__main__":
    main()

