"""Bound the stable fold from a degree-160 finite scalar projection.

Run on the archived curve-160.json or on its regenerated fold report.
Only the Python standard library is used. This program consumes the full
residual envelopes established by the fold verifier and reconstructs all
scalar inverse, iteration and geometry bounds independently.
"""

import argparse
import json
from fractions import Fraction as F
from pathlib import Path


DEGREE = 160
UNIT = 1 << 184
WIDTH = F(11, 10)
UPPER_SQRT_TWO = F(99, 70)
GRID = 10**45
ALPHA = F(11, 14)
U = F(41, 100)
R = F(81, 200)
BALL = F(1, 10**11)
RESPONSE_TUBE = F(11, 200)
TAIL_CAP = F(1, 50_000_000)
SOURCE = "0dcffd9acbd1256e2d61f736d1560e5938259d3567e2f8f78b31ffe96e7ea37e"
RESIDUAL = "bd0c30c5409416e3f4d437e79ba225ff5dad8305265caa1f46d4b94fff7ee5f1"
DEFAULT_REPORT = (
    Path(__file__).resolve().parent / "reference" / "curve-160.json"
)


def up(value):
    """Round a signed rational toward positive infinity."""
    return F(-((-value.numerator * GRID) // value.denominator), GRID)


def down(value):
    return -up(-value)


def norm(coefficients, scale=1):
    """Exact weighted coefficient sum at U, rounded up once."""
    value = F(0)
    for coefficient in reversed(coefficients):
        value = U * value + abs(coefficient)
    return up(value / scale)


def nearest_integer(numerator, denominator):
    assert denominator
    value = (2 * abs(numerator) + abs(denominator)) // (2 * abs(denominator))
    return value if numerator * denominator >= 0 else -value


def inverse_polynomial(poly):
    """Return dyadic approximate inverse coefficients in units of 1/UNIT."""
    coefficients = [nearest_integer(UNIT**3, poly[0])]
    for n in range(1, 2 * DEGREE + 1):
        implicit = sum(
            poly[j] * coefficients[n - j]
            for j in range(1, min(n + 1, len(poly)))
        )
        coefficients.append(nearest_integer(-implicit, poly[0]))
    return coefficients


def product(left, right):
    out = [0] * (len(left) + len(right) - 1)
    nonzero_right = [(j, coefficient) for j, coefficient in enumerate(right) if coefficient]
    for i, a in enumerate(left):
        if a:
            for j, b in nonzero_right:
                out[i + j] += a * b
    return out


def inverse_defect(poly, approx):
    error = product(poly, approx)
    error[0] -= UNIT**3
    return norm(error, UNIT**3)


def reference_bounds(report):
    assert report["n"] == DEGREE and report["unit"] == UNIT
    assert F(report["width"]) == WIDTH
    assert report["source"] == SOURCE and report["residual"] == RESIDUAL

    a = report["a"]
    assert len(a) == DEGREE + 1 and a[1] == UNIT and not any(a[::2])
    assert all(type(coefficient) is int for coefficient in a)
    amplitude_bound = norm(a, UNIT)

    determinant = [pair[0] for pair in report["D"]]
    response = report["H"]
    assert len(determinant) == 2 * DEGREE + 2 and len(response) == 2 * DEGREE
    assert all(len(pair) == 2 and pair[1] == 0 for pair in report["D"])
    assert determinant[0] == UNIT**2 and response[0] < 0
    assert not any(determinant[1::2]) and not any(response[1::2])
    assert all(type(coefficient) is int for coefficient in determinant + response)

    det_inv = inverse_polynomial(determinant)
    response_inv = inverse_polynomial(response)
    det_defect = inverse_defect(determinant, det_inv)
    response_defect = inverse_defect(response, response_inv)
    assert det_defect < 1 and response_defect < 1, "scalar inverse defects"
    j0 = up(norm(det_inv, UNIT) / (1 - det_defect))
    k = up(UPPER_SQRT_TWO * norm(product(determinant, response_inv), UNIT**3)
           / (1 - response_defect))

    data = report["data"]
    assert len(data) == 8
    for j, (row, scale) in enumerate(data):
        assert len(row) == 2 * DEGREE + 2 and row[0] == 0
        assert all(type(v) is int and v >= 0 for v in row)
        expected = UNIT if j < 4 else 56 * UNIT**2
        assert scale == expected * WIDTH.denominator**(2 * DEGREE + 2)
    c, d, r, t, ew, ed, er, et = (norm(row, scale) for row, scale in data)
    w = 1 + c
    v = d + r + t
    transverse = UPPER_SQRT_TWO * WIDTH**2

    oscillation = up(
        4 * DEGREE * (1 + UPPER_SQRT_TWO) * (w * ew + d * ed + r * er + t * et)
    )
    assert j0 * oscillation < 1, "full determinant inverse"
    j = up(j0 / (1 - j0 * oscillation))
    numerator = up(2 * transverse * (d * r + w * t))
    response_error = up(j0 * j * oscillation * numerator)
    g_ref = down(U / k - response_error)
    b_ref = up(transverse * (1 + 2 * j * v * (w + v)))
    p_ref = up(2 * (w + v) * j * (ew + ed + er + et))
    assert g_ref > F(28, 100) and b_ref < 162 and p_ref < F(14, 10**10)
    assert amplitude_bound < 1, "amplitude norm"
    return g_ref, b_ref, p_ref, amplitude_bound


def uniform_tail():
    """Bounds for every complex wave in the closed ball of radius BALL."""
    q_change = 162 * BALL
    g = F(28, 100) - q_change
    b = 162 + q_change
    p = F(14, 10**10) + q_change
    z = RESPONSE_TUBE
    assert 0 < z < g
    inv = 1 / (g - z)
    m = 1 + (b + z) * inv
    gauge = 140 * m * p
    assert gauge < 1 and b * gauge / (1 - gauge) <= z, "response tube"
    ratio = 35 * m * m * p / (1 - gauge)
    assert ratio <= F(1, 4), "quadratic iteration"
    tail = inv * p / (1 - ratio)
    assert tail < TAIL_CAP and TAIL_CAP < U, "uniform tail and orientation"
    return tail, gauge, ratio


def quotient_polynomial(a):
    coefficients = []
    previous = F(0)
    for coefficient in a[1::2]:
        previous = F(coefficient, UNIT) + 2 * ALPHA * previous
        coefficients.append(previous)
    assert coefficients[0] == 1 and coefficients[1] < 0
    return coefficients


def derivative(coefficients, u):
    return sum((2 * j + 1) * c * u**(2 * j) for j, c in enumerate(coefficients))


def polynomial(coefficients, u):
    return sum(c * u**(2 * j + 1) for j, c in enumerate(coefficients))


def geometry(report):
    c = quotient_polynomial(report["a"])
    d = 1 - 2 * ALPHA * U**2
    assert d > 0 and R < U
    q = (TAIL_CAP + 2 * ALPHA * abs(c[-1]) * U**(DEGREE + 1)) / d
    loss = 18 * q / (U**3 * (1 - (R / U)**2)**3)
    higher = sum(
        j * j * (2 * j + 1) * max(0, a) * R**(2 * j - 2)
        for j, a in enumerate(c) if j >= 2
    )
    gap = -3 * c[1] - higher - loss
    assert gap > F(1, 2), "angular separation and strict concavity"

    left, right = F(369, 1000), F(37, 100)
    left_slope = derivative(c, left)
    right_slope = derivative(c, right)
    left_error = q / (U - left)
    right_error = q / (U - right)
    assert 0 < left < right < R
    assert left_slope > left_error and right_slope < -right_error, "fold bracket"
    fold_low = polynomial(c, right) - q
    fold_high = polynomial(c, left) + q + (left_slope + left_error) * (right - left)
    assert F(303, 1000) < fold_low <= fold_high < F(304, 1000), "critical value"
    x_at_end = polynomial(c, R)
    target = F(3, 10)
    assert 0 < x_at_end - q < x_at_end + q < target

    al, bl, ar, br = (F(k, 1000) for k in (348, 349, 388, 389))
    assert 0 < al < bl < left < right < ar < br < R
    assert polynomial(c, al) + q < target < polynomial(c, bl) - q
    assert polynomial(c, br) + q < target < polynomial(c, ar) - q
    mass_gap = ALPHA * (ar**2 - bl**2) / UPPER_SQRT_TWO
    assert mass_gap > F(3, 200)
    return q, gap, (fold_low, fold_high), mass_gap


def decimal(x, places=16, upper=True):
    scale = 10**places
    grid = -((-x.numerator * scale) // x.denominator) if upper else x.numerator * scale // x.denominator
    integer, fractional = divmod(abs(grid), scale)
    sign = "-" if grid < 0 else ""
    return f"{sign}{integer}.{fractional:0{places}d}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, nargs="?", default=DEFAULT_REPORT)
    args = parser.parse_args()
    assert __debug__, "use Python without -O"
    report = json.loads(args.report.read_text(encoding="utf-8"))
    g, b, p, amplitude = reference_bounds(report)
    tail, gauge, ratio = uniform_tail()
    q, gap, (fold_low, fold_high), mass_gap = geometry(report)
    print(f"reference response >= {decimal(g, upper=False)}, direction <= {decimal(b)}")
    print(f"reference defect <= {decimal(p)}, amplitude <= {decimal(amplitude)}")
    print(f"wave radius {BALL}, amplitude tail <= {decimal(tail)}")
    print(f"gauge <= {decimal(gauge)}, Newton ratio <= {decimal(ratio)}")
    print(f"physical wave tail <= {decimal(q)}, shape surplus >= {decimal(gap, upper=False)}")
    print(f"fold value in [{decimal(fold_low, upper=False)}, {decimal(fold_high)}]")
    print(f"two masses at 3/10 separated by at least {decimal(mass_gap, upper=False)}")


if __name__ == "__main__":
    main()
