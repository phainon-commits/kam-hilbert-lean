"""Independent degree-by-degree 2x2 matrix verifier. No import from the generator."""
import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import groupby
import json
from math import gcd, isqrt, lcm
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent
ORDERS = range(2, 29)
RADII = tuple(map(F, ("1/25", "1/10", "1/8", "3/20", "1/5")))
DEFAULT_RADIUS = RADII[0]
WIDTHS = (F(11, 10), F(6, 5))
PUBLISHED_SCALE = 10**28
FINE_SCALE = 10**46
MAX_BYTES = 256 * 1024**2
MAX_DIGITS = 20000
ZERO_MODE = (0, 0)
ZERO = (0, 0, 0, 0, 1)
ONE = (1, 0, 0, 0, 1)
I = (0, 0, 1, 0, 1)
MINUS_I = (0, 0, -1, 0, 1)
I_ROOT = (0, 0, 0, 1, 1)
U_NAMES = ("w", "u_D", "u_R", "u_I")
U_NORMS = ("w_minus_one", *U_NAMES[1:])
R_NAMES = ("scalar", "D", "R", "I")
COORDINATES = {"U": ["real", "imaginary", "imaginary", "real"],
               "residual": ["imaginary", "real", "real", "imaginary"]}
RATIONAL = re.compile(r"-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?")


class InvalidCertificate(ValueError):
    pass


def require(condition, error):
    if not condition:
        raise InvalidCertificate(error)


def rat(text):
    require(isinstance(text, str) and len(text) <= 2 * MAX_DIGITS + 3
            and RATIONAL.fullmatch(text) is not None, "malformed rational number")
    for part in text.lstrip("-").split("/"):
        require(len(part) <= MAX_DIGITS, "oversized integer in rational number")
    return F(text)


def normal(a, b, c, d, den):
    common = gcd(a, b, c, d, den)
    return a // common, b // common, c // common, d // common, den // common


def negative(value):
    a, b, c, d, den = value
    return -a, -b, -c, -d, den


def scaled(value, num, den=1):
    a, b, c, d, divisor = value
    return normal(num * a, num * b, num * c, num * d, den * divisor)


def field_add(left, right):
    den = lcm(left[4], right[4])
    ml, mr = den // left[4], den // right[4]
    numbers = tuple(ml * left[j] + mr * right[j] for j in range(4))
    return normal(*numbers, den)


def field_product(left, right):
    """Multiplication in the independent basis [1,sqrt(2),i,i sqrt(2)]."""
    sums = [0] * 4
    for j, v in enumerate(left[:4]):
        if not v:
            continue
        for k, w in enumerate(right[:4]):
            if w:
                common = j & k
                term = v * w
                if common & 1:
                    term *= 2
                if common & 2:
                    term = -term
                sums[j ^ k] += term
    return normal(*sums, left[4] * right[4])


def point_field(rational, radical, imaginary):
    den = lcm(rational.denominator, radical.denominator)
    a = rational.numerator * (den // rational.denominator)
    b = radical.numerator * (den // radical.denominator)
    return normal(0, 0, a, b, den) if imaginary else normal(a, b, 0, 0, den)


def add_mode(target, mode, value):
    if value == ZERO:
        return
    new = field_add(target.get(mode, ZERO), value)
    if new == ZERO:
        target.pop(mode, None)
    else:
        target[mode] = new


def sign_nonnegative(a, b):
    if a < 0:
        return b > 0 and 2 * b**2 >= a**2
    return b >= 0 or a**2 >= 2 * b**2


def add_poly(target, source, multiplier=ONE, num=1, den=1):
    for mode, coeff in source.items():
        add_mode(target, mode, scaled(field_product(coeff, multiplier), num, den))


def product_add(target, left, right, sign):
    for (a, b), entry in left.items():
        for (c, d), other in right.items():
            value = field_product(entry, other)
            add_mode(target, (a + c, b + d), value if sign == 1 else negative(value))


def matrix_product_add(target, left, right, sign):
    for row in range(2):
        for column in range(2):
            for inner in range(2):
                product_add(target[row * 2 + column], left[row * 2 + inner],
                            right[inner * 2 + column], sign)


def coeff_row(row):
    require(isinstance(row, list) and len(row) == 5, "malformed coefficient row")
    n, a, b, _, _ = row
    require(type(n) is type(a) is type(b) is int, "noninteger Fourier-Taylor row")
    return n


def groups(rows, imaginary, order, *, remainder=False):
    max_order = 2 * order + 1 if remainder else order
    prev = -1
    for degree, group in groupby(rows, coeff_row):
        require(prev < degree <= max_order, "noncanonical degree or residual exceeds bound")
        if remainder:
            require(degree > order, "supplied residual has a coefficient below N+1")
        prev = degree
        modes = {}
        previous_mode = (-max_order - 1, -max_order - 1)
        for j, a, b, r, s in group:
            mode = (a, b)
            require(previous_mode < mode, "duplicated or unsorted Fourier row")
            previous_mode = mode
            limit = min(degree, order + 1) if remainder else degree
            require(max(abs(a), abs(b)) <= limit, "Fourier support exceeds the polynomial degree")
            require(j % 2 == a % 2 == b % 2, "incorrect lattice parity")
            coefficient = point_field(rat(r), rat(s), imaginary)
            require(coefficient != ZERO, "explicit zero in sparse Fourier data")
            modes[mode] = coefficient
        for (a, b), (r, s, t, u, den) in modes.items():
            require(modes.get((-a, -b)) == (r, s, -t, -u, den), "real Fourier symmetry failed")
        yield degree, modes


def get_coefficients(rows, imaginary, order, component):
    all_degrees = [{} for _ in range(order + 1)]
    for degree, modes in groups(rows, imaginary, order):
        require(degree % 2 == (0 if component < 2 else 1), "incorrect parameter parity of U")
        if degree > 0 and component < 2:
            require(ZERO_MODE not in modes, "nonzero fixed gauge mean")
        all_degrees[degree] = modes
    if component == 0:
        require(all_degrees[0] == {ZERO_MODE: ONE}, "incorrect initial scalar")
    else:
        require(not all_degrees[0], "nonzero initial vector")
    return all_degrees


def frames(u):
    for w, d, r, t in zip(*u):
        top, right, left, bottom = dict(w), dict(t), dict(t), dict(w)
        add_poly(top, r, I)
        add_poly(bottom, r, MINUS_I)
        right = {mode: negative(value) for mode, value in right.items()}
        add_poly(right, d, I)
        add_poly(left, d, I)
        yield top, right, left, bottom


def drives(order, kappa):
    """Matrices for A(-delta e1+G), assembled directly from P and Q."""
    f_modes = ((-1, -1), (-1, 1), (1, -1), (1, 1))
    for degree in range(order + 2):
        if degree == 0:
            axial = {ZERO_MODE: (0, 0, -1, 0, 4)}
            z = ZERO
        else:
            axial_coeff = scaled(field_product(kappa[degree], I), 1, 2) if degree <= order else ZERO
            axial = {ZERO_MODE: axial_coeff} if axial_coeff != ZERO else {}
            if degree == 1:
                z = (0, 0, 0, 1, 8)
            else:
                z = scaled(field_product(I_ROOT, kappa[degree - 1]), -1, 4)
        diagonal = dict.fromkeys(f_modes, z) if z != ZERO else {}
        other_diagonal = dict.fromkeys(f_modes, negative(z)) if diagonal else {}
        yield diagonal, axial, axial, other_diagonal


def angular_into(target, source):
    for (a, b), coeff in source.items():
        add_mode(target, (a, b), field_product(coeff, (0, 0, a, b, 1)))


def independent_residual(order, kappa, u):
    all_frames = list(frames(u))
    all_drives = list(drives(order, kappa))
    for n in range(2 * order + 2):
        matrix = ({}, {}, {}, {})
        if n <= order:
            for entry, frame in zip(matrix, all_frames[n]):
                angular_into(entry, frame)
            matrix_product_add(matrix, all_frames[n], all_drives[0], 1)
        first = max(0, n - order)
        last = min(n, order + 1)
        for j in range(first, last + 1):
            matrix_product_add(matrix, all_drives[j], all_frames[n - j], -1)
        if n <= order:
            require(not any(matrix), "matrix equation fails at or below order N")
            yield n, ({}, {}, {}, {})
            continue
        e00, e01, e10, e11 = matrix
        scalar, d, r, t = {}, {}, {}, {}
        add_poly(scalar, e00, num=1, den=2)
        add_poly(scalar, e11, num=1, den=2)
        add_poly(d, e01, MINUS_I, 1, 2)
        add_poly(d, e10, MINUS_I, 1, 2)
        add_poly(r, e00, MINUS_I, 1, 2)
        add_poly(r, e11, I, 1, 2)
        add_poly(t, e10, num=1, den=2)
        add_poly(t, e01, num=-1, den=2)
        require(ZERO_MODE not in scalar, "nonzero scalar mean in complete residual")
        yield n, (scalar, d, r, t)


@dataclass
class BoundedSum:
    lo: int = 0
    hi: int = 0
    count: int = 0

    def append(self, coefficient, weight):
        r, s, t, u, d = coefficient
        require(not ((r or s) and (t or u)), "coefficient is outside the real/imaginary encoding")
        a, b = r + t, s + u
        if not sign_nonnegative(a, b):
            a, b = -a, -b
        a *= FINE_SCALE * weight.numerator
        b *= FINE_SCALE * weight.numerator
        denominator = d * weight.denominator
        floored = isqrt(2 * b * b)
        if b > 0:
            left, right = a + floored, a + floored + 1
        elif b < 0:
            left, right = a - floored - 1, a - floored
        else:
            left, right = a, a
        self.lo += left // denominator
        self.hi += -((-right) // denominator)
        self.count += 1

    def verify_bound(self, claimed, exact_on_tie):
        published = rat(claimed)
        units = published * FINE_SCALE
        require(published >= 0 and (published * PUBLISHED_SCALE).denominator == 1,
                "bound off the prescribed rational grid")
        require(self.lo <= units, "claimed bound falls below the directed norm interval")
        if units < self.hi:
            # Legacy files round the exact sum once. Only an ambiguous tie uses a common sum.
            a, b = exact_on_tie()
            require(sign_nonnegative(published - a, -b), "claimed norm is below the exact sum")
        require(units - self.lo <= FINE_SCALE // PUBLISHED_SCALE + self.count,
                "bound is looser than one final rounding step plus directed term roundoff")


def exact_on_tie(rows, radius, width, omit_initial=False):
    a, b = F(0), F(0)
    for n, k, l, r, s in rows:
        if omit_initial and n == 0:
            continue
        w = radius**n * width ** (abs(k) + abs(l))
        r, s = rat(r), rat(s)
        if not sign_nonnegative(r, s):
            w = -w
        a, b = a + r * w, b + s * w
    return a, b


def append_degree(sums, radius, width, degree, modes):
    eps_weight = radius**degree
    weights = {}
    for (a, b), coefficient in modes.items():
        length = abs(a) + abs(b)
        if length not in weights:
            weights[length] = eps_weight * width**length
        sums.append(coefficient, weights[length])


def verify(data, expected_radius=DEFAULT_RADIUS):
    order = data["n"]
    radius = rat(data["radius"])
    require(type(order) is int and order in ORDERS and radius in RADII and radius == expected_radius,
            "wrong order or radius")
    require(data["rounding_scale"] == PUBLISHED_SCALE, "unsupported rounding scale")
    require(data["coefficient_coordinates"] == COORDINATES, "wrong coordinate convention")
    require(set(data["U"]) == set(U_NAMES) and set(data["residual"]) == set(R_NAMES),
            "wrong component names")
    kappa = [point_field(rat(a), rat(b), False) for a, b in data["kappa"]]
    require(len(kappa) == order + 1 and kappa[0] == ZERO and all(k == ZERO for k in kappa[1::2]),
            "mass correction has the wrong degree, initial value, or parity")
    require(kappa[2] == (11, 0, 0, 0, 14), "wrong kappa_2")
    u = [get_coefficients(data["U"][name], j in (1, 2), order, j)
         for j, name in enumerate(U_NAMES)]

    state = {t: [BoundedSum() for _ in range(4)] for t in WIDTHS}
    tail = {t: [BoundedSum() for _ in range(4)] for t in WIDTHS}
    residual_iters = [iter(groups(data["residual"][name], j in (0, 3), order, remainder=True))
                      for j, name in enumerate(R_NAMES)]
    next_claim = [next(it, None) for it in residual_iters]
    terms = 0
    for degree, found in independent_residual(order, kappa, u):
        for j, modes in enumerate(found):
            wanted = next_claim[j]
            if wanted and wanted[0] == degree:
                require(wanted[1] == modes, f"residual coefficients differ at degree {degree}, component {j}")
                next_claim[j] = next(residual_iters[j], None)
            else:
                require(not modes, f"unsupplied residual at degree {degree}, component {j}")
            terms += len(modes)
            for t in WIDTHS:
                append_degree(tail[t][j], radius, t, degree, modes)
    require(not any(next_claim), "unused claimed residual terms")
    for j, degrees in enumerate(u):
        for degree, modes in enumerate(degrees):
            if j != 0 or degree != 0:
                for t in WIDTHS:
                    append_degree(state[t][j], radius, t, degree, modes)

    kappa_sum = BoundedSum()
    for j, coeff in enumerate(kappa):
        if coeff != ZERO:
            kappa_sum.append(coeff, radius**j)
    kappa_rows = ([j, 0, 0, a, b] for j, (a, b) in enumerate(data["kappa"]))
    kappa_sum.verify_bound(data["kappa_upper"], lambda: exact_on_tie(kappa_rows, radius, F(1)))
    require(set(data["norm_upper"]) == {str(t) for t in WIDTHS}, "wrong bandwidth data")
    for t in WIDTHS:
        norms = data["norm_upper"][str(t)]
        require(set(norms["U"]) == set(U_NORMS) and set(norms["residual"]) == set(R_NAMES),
                "norm components do not match the certificate")
        for j, key in enumerate(U_NORMS):
            rows = data["U"][U_NAMES[j]]
            state[t][j].verify_bound(norms["U"][key],
                                     lambda: exact_on_tie(rows, radius, t, j == 0))
        for j, key in enumerate(R_NAMES):
            rows = data["residual"][key]
            tail[t][j].verify_bound(norms["residual"][key],
                                    lambda: exact_on_tie(rows, radius, t))
    return {"order": order, "radius": str(radius), "residual_coefficients": terms,
            "residual_degree": max((row[0] for rows in data["residual"].values()
                                    for row in rows), default=0)}


def read_bounded(path):
    size = path.stat().st_size
    require(0 < size <= MAX_BYTES, "certificate exceeds the uncompressed size limit")
    with path.open("rb") as stream:
        contents = stream.read(size + 1)
    require(len(contents) == size, "certificate size changed while reading")
    return json.loads(contents)


def main():
    sys.set_int_max_str_digits(MAX_DIGITS)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, choices=ORDERS)
    parser.add_argument("--radius", type=F, choices=RADII, default=DEFAULT_RADIUS)
    parser.add_argument("--file", type=Path, help="read an existing compatible JSON certificate")
    args = parser.parse_args()
    suffix = "" if args.radius == DEFAULT_RADIUS else f"-r{args.radius.numerator}_{args.radius.denominator}"
    path = args.file if args.file else ROOT / f"order{args.order:02d}{suffix}.json"
    data = read_bounded(path)
    require(data["n"] == args.order, "certificate order disagrees with the requested order")
    print(verify(data, expected_radius=args.radius))


if __name__ == "__main__":
    main()

