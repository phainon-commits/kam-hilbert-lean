"""Exact, bounded Fourier-Taylor generator for the v40 double-frequency example."""
import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
import json
from math import gcd, isqrt, lcm
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
ORDERS = range(2, 29)
RADII = tuple(map(F, ("1/25", "1/10", "1/8", "3/20", "1/5")))
WIDTHS = (F(11, 10), F(6, 5))
DEFAULT_RADIUS = RADII[0]
ROUND_SCALE = 10**28
FINE_SCALE = 10**46
MAX_BYTES = 256 * 1024**2
MAX_DIGITS = 20000
ZERO_MODE = (0, 0)
F_MODES = ((-1, -1), (-1, 1), (1, -1), (1, 1))
U_NAMES = ("w", "u_D", "u_R", "u_I")
R_NAMES = ("scalar", "D", "R", "I")
NORM_NAMES = ("w_minus_one", *U_NAMES[1:])
COORDINATES = {"U": ["real", "imaginary", "imaginary", "real"],
               "residual": ["imaginary", "real", "real", "imaginary"]}


@dataclass(frozen=True, slots=True)
class Q:
    """(a+b sqrt(2))/d with ordinary integers and one common denominator."""
    a: int
    b: int = 0
    d: int = 1

    @staticmethod
    def make(a, b, d=1):
        if d == 0:
            raise ZeroDivisionError("Quadratic field denominator")
        common = gcd(a, b, d)
        if d < 0:
            common = -common
        return Q(a // common, b // common, d // common)

    def __bool__(self):
        return bool(self.a or self.b)

    def __neg__(self):
        return Q(-self.a, -self.b, self.d)

    def __add__(self, other):
        if not self:
            return other
        if not other:
            return self
        if self.d == other.d:
            return Q.make(self.a + other.a, self.b + other.b, self.d)
        denominator = lcm(self.d, other.d)
        l, r = denominator // self.d, denominator // other.d
        return Q.make(l * self.a + r * other.a, l * self.b + r * other.b, denominator)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        if not self or not other:
            return Z
        return Q.make(self.a * other.a + 2 * self.b * other.b,
                      self.a * other.b + self.b * other.a, self.d * other.d)

    def scale(self, numerator, denominator=1):
        return Q.make(self.a * numerator, self.b * numerator, self.d * denominator)

    def inverse(self):
        return Q.make(self.a * self.d, -self.b * self.d, self.a**2 - 2 * self.b**2)

    def positive(self):
        if self.a >= 0:
            return self.b >= 0 or self.a**2 >= 2 * self.b**2
        return self.b > 0 and 2 * self.b**2 >= self.a**2

    def data(self):
        return [str(F(self.a, self.d)), str(F(self.b, self.d))]


Z = Q(0)
ONE = Q(1)
DELTA = Q(1, 0, 2)
SQRT2 = Q(0, 1)
TILT = Q(0, -2)


def add_mode(target, mode, value):
    if value:
        combined = target.get(mode, Z) + value
        if combined:
            target[mode] = combined
        else:
            del target[mode]


def drive_product(target, coefficient, source, oscillating=False):
    if not coefficient or not source:
        return
    if oscillating:
        coefficient = coefficient.scale(1, 4)
        for (a, b), value in source.items():
            term = coefficient * value
            for c, d in F_MODES:
                add_mode(target, (a + c, b + d), term)
    else:
        for mode, value in source.items():
            add_mode(target, mode, coefficient * value)


@cache
def frequency(mode):
    return Q(*mode)


@cache
def axis_inverse(mode):
    return frequency(mode).inverse().scale(1, 2)


@cache
def transverse_inverse(mode):
    nu = frequency(mode)
    return (Q(1, 0, 4) - nu * nu).inverse().scale(1, 2)


def force_two(kappa, order):
    if order == 1:
        return SQRT2
    return TILT * kappa[order - 1] if order - 1 < len(kappa) else Z


def right_sides(kappa, fields, order):
    """Twice the projected RHS, omitting the unknown kappa[order] during recursion."""
    w, d, r, s = fields
    scalar, axis, transverse, third = {}, {}, {}, {}
    first = max(1, order - len(w) + 1)
    last = min(order, len(kappa))
    for j in range(first, last + 1):
        i = order - j
        a = kappa[j] if j < len(kappa) else Z
        t = force_two(kappa, j)
        drive_product(scalar, -a, d[i])
        drive_product(scalar, -t, r[i], oscillating=True)
        drive_product(axis, a, w[i])
        drive_product(axis, -t, s[i], oscillating=True)
        drive_product(transverse, t, w[i], oscillating=True)
        drive_product(transverse, a, s[i])
        drive_product(third, -a, r[i])
        drive_product(third, t, d[i], oscillating=True)
    return scalar, axis, transverse, third


def build(order):
    w, d, r, s = ([{ZERO_MODE: ONE}], [{}], [{}], [{}])
    fields = (w, d, r, s)
    kappa = [Z]
    for n in range(1, order + 1):
        scalar, axis, transverse, third = right_sides(kappa, fields, n)
        if ZERO_MODE in scalar:
            raise ArithmeticError(f"scalar mean obstruction at order {n}")
        kappa.append(-axis.pop(ZERO_MODE, Z))
        w.append({k: v * axis_inverse(k) for k, v in scalar.items()})
        d.append({k: -v * axis_inverse(k) for k, v in axis.items()})
        next_r, next_s = {}, {}
        for k in transverse.keys() | third.keys():
            nu, inv = frequency(k), transverse_inverse(k)
            a, b = transverse.get(k, Z), third.get(k, Z)
            add_mode(next_r, k, (nu * a - DELTA * b) * inv)
            add_mode(next_s, k, (DELTA * a - nu * b) * inv)
        r.append(next_r)
        s.append(next_s)
    if kappa[2] != Q(11, 0, 14) or any(kappa[1::2]):
        raise ArithmeticError("mass correction violates its quadratic coefficient or parity")
    return kappa, fields


def residual_degrees(kappa, fields, order):
    """Stream the complete residual through degree 2N+1, without truncating kappa Q."""
    w, d, r, s = fields
    for n in range(2 * order + 2):
        terms = [{k: -v.scale(1, 2) for k, v in component.items()}
                 for component in right_sides(kappa, fields, n)]
        if n <= order:
            for k, value in w[n].items():
                add_mode(terms[0], k, frequency(k) * value)
            for k, value in d[n].items():
                add_mode(terms[1], k, -frequency(k) * value)
            for k, value in r[n].items():
                add_mode(terms[2], k, -frequency(k) * value)
                add_mode(terms[3], k, -DELTA * value)
            for k, value in s[n].items():
                add_mode(terms[2], k, DELTA * value)
                add_mode(terms[3], k, frequency(k) * value)
            if any(terms):
                raise ArithmeticError(f"nonzero residual at degree {n} within N")
        if ZERO_MODE in terms[0]:
            raise ArithmeticError(f"nonzero scalar residual mean at degree {n}")
        yield n, terms


@cache
def weight(radius, width, order, length):
    return radius**order * width**length


def upper_units(coefficient, value_weight):
    """Integer ceiling for FINE_SCALE times one weighted exact absolute value."""
    value = coefficient if coefficient.positive() else -coefficient
    scale = value_weight.numerator * FINE_SCALE
    radical = value.b * scale
    root = isqrt(2 * radical**2)
    radical_ceiling = root + 1 if radical > 0 else -root
    upper_numerator = value.a * scale + radical_ceiling
    denominator = value.d * value_weight.denominator
    return -((-upper_numerator) // denominator)


def norm_units(modes, radius, width, order):
    return sum(upper_units(coefficient, weight(radius, width, order, abs(a) + abs(b)))
               for (a, b), coefficient in modes.items())


def publish_norm(units):
    quantum = FINE_SCALE // ROUND_SCALE
    return str(F(-((-units) // quantum), ROUND_SCALE))


def coefficients_rows(order, modes):
    for (a, b), value in sorted(modes.items()):
        yield [order, a, b, *value.data()]


def certificate_metadata(n, radius, kappa, fields):
    state = {str(t): [sum(norm_units(modes, radius, t, k)
                          for k, modes in enumerate(part) if j != 0 or k != 0)
                      for j, part in enumerate(fields)] for t in WIDTHS}
    correction = sum(upper_units(v, radius**j) for j, v in enumerate(kappa) if v)
    metadata = {"n": n, "radius": str(radius), "rounding_scale": ROUND_SCALE,
                "kappa": [value.data() for value in kappa],
                "coefficient_coordinates": COORDINATES,
                "kappa_upper": publish_norm(correction)}
    return metadata, state


def bounds(radius, state, tail):
    return {str(t): {"U": dict(zip(NORM_NAMES, map(publish_norm, state[str(t)]))),
                     "residual": dict(zip(R_NAMES, map(publish_norm, tail[str(t)])))}
            for t in WIDTHS}


def parameter_check(order, radius):
    if type(order) is not int or order not in ORDERS or radius not in RADII:
        raise ValueError("select order 2 to 28 and one of the supported rational radii")


def form_certificate(n, radius=DEFAULT_RADIUS):
    """In-memory compatibility API for tests and consumers of the original format."""
    parameter_check(n, radius)
    kappa, fields = build(n)
    meta, state = certificate_metadata(n, radius, kappa, fields)
    meta["U"] = {
        label: [row for order, modes in enumerate(part) for row in coefficients_rows(order, modes)]
        for label, part in zip(U_NAMES, fields)
    }
    tail = {str(t): [0] * 4 for t in WIDTHS}
    tail_rows = {label: [] for label in R_NAMES}
    for order, parts in residual_degrees(kappa, fields, n):
        for j, (label, part) in enumerate(zip(R_NAMES, parts)):
            tail_rows[label].extend(coefficients_rows(order, part))
            for t in WIDTHS:
                tail[str(t)][j] += norm_units(part, radius, t, order)
    meta["residual"] = tail_rows
    meta["norm_upper"] = bounds(radius, state, tail)
    return meta


def dump_line(value, stream):
    json.dump(value, stream, separators=(",", ":"))


def write_certificate(path, n, radius):
    """CLI path streams independent residual components to disk for N up to 28."""
    parameter_check(n, radius)
    kappa, fields = build(n)
    meta, state = certificate_metadata(n, radius, kappa, fields)
    tail = {str(t): [0] * 4 for t in WIDTHS}
    with TemporaryDirectory(dir=path.parent, prefix="quat-") as spool_name:
        spool = Path(spool_name)
        for label in R_NAMES:
            (spool / label).write_text("[", encoding="ascii")
        first_row = [True] * 4
        for order, parts in residual_degrees(kappa, fields, n):
            for j, (label, part) in enumerate(zip(R_NAMES, parts)):
                if not part:
                    continue
                with (spool / label).open("a", encoding="ascii") as out:
                    for row in coefficients_rows(order, part):
                        if not first_row[j]:
                            out.write(",")
                        dump_line(row, out)
                        first_row[j] = False
                for t in WIDTHS:
                    tail[str(t)][j] += norm_units(part, radius, t, order)
        meta["norm_upper"] = bounds(radius, state, tail)
        temp_path = spool / "certificate.json"
        with temp_path.open("w", encoding="ascii") as out:
            out.write("{")
            for key, value in meta.items():
                dump_line(key, out)
                out.write(":")
                dump_line(value, out)
                out.write(",")
            out.write('"U":{')
            for j, (label, part) in enumerate(zip(U_NAMES, fields)):
                if j:
                    out.write(",")
                dump_line(label, out)
                out.write(":[")
                first = True
                for order, modes in enumerate(part):
                    for row in coefficients_rows(order, modes):
                        if not first:
                            out.write(",")
                        dump_line(row, out)
                        first = False
                out.write("]")
            out.write('},"residual":{')
            for j, label in enumerate(R_NAMES):
                if j:
                    out.write(",")
                dump_line(label, out)
                out.write(":")
                with (spool / label).open(encoding="ascii") as source:
                    shutil.copyfileobj(source, out)
                out.write("]")
            out.write("}}\n")
        if temp_path.stat().st_size > MAX_BYTES:
            raise ValueError("certificate exceeds the uncompressed size limit")
        temp_path.replace(path)
    return meta


def path_for(order, radius):
    suffix = "" if radius == DEFAULT_RADIUS else f"-r{radius.numerator}_{radius.denominator}"
    return ROOT / f"order{order:02d}{suffix}.json"


def main():
    sys.set_int_max_str_digits(MAX_DIGITS)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, choices=ORDERS)
    parser.add_argument("--radius", type=F, choices=RADII, default=DEFAULT_RADIUS)
    args = parser.parse_args()
    path = path_for(args.order, args.radius)
    report = write_certificate(path, args.order, args.radius)
    print(f"N={args.order}, radius={args.radius}, {path.stat().st_size} bytes: {path.name}")
    print(json.dumps(report["norm_upper"], indent=2))
    print(f"kappa upper: {report['kappa_upper']}")


if __name__ == "__main__":
    main()

