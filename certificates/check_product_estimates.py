"""Finite rational probes for the infinite-product measure argument."""

from fractions import Fraction as F
from math import prod


def triangular_root(couplings, target, stop):
    result = list(target)
    for i in range(stop, 0, -1):
        result[i - 1] = target[i - 1] - couplings[i - 1] * (2 * result[i] - 1)
    return result


def metric(left, right):
    return max(abs(a - b) / i**2 for i, (a, b) in enumerate(zip(left, right), start=1))


def check_truncation():
    gamma, c = F(1, 13), F(1, 8)
    q = c / (1 - c)
    dimension = 18
    targets = [F(1, 3) if i % 2 else F(2, 3) for i in range(dimension)]
    couplings = [gamma * c / (2 * i**2 * (i + 1)**2) for i in range(1, dimension)]
    root = triangular_root(couplings, targets, dimension - 1)
    for stop in range(1, dimension - 1):
        truncated = triangular_root(couplings, targets, stop)
        assert metric(truncated, root) <= gamma * c / ((1 - q) * (stop + 1)**4)
        assert all(F(0) <= value <= F(1) for value in truncated)
    assert metric(targets, root) > 0


def check_weighted_box():
    gamma, c = F(1, 20), F(1, 7)
    dimension = 12
    weights = [F(1, i**2) for i in range(1, dimension + 1)]
    radii = [gamma * c * beta for beta in weights]
    lips = [c * beta / (1 - c) for beta in weights]
    slopes = [min(2 * radius, beta * lip)
              for radius, beta, lip in zip(radii, weights, lips)]
    side = weights[-1] / 10
    side_lengths = [side / beta for beta in weights]
    old_volume = prod(side_lengths)
    new_volume = prod((1 + slope) * length for slope, length in zip(slopes, side_lengths))
    anisotropic_bound = prod(1 + beta * lip for beta, lip in zip(weights, lips))
    unweighted_bound = prod(1 + lip for lip in lips)
    assert 1 < new_volume / old_volume <= anisotropic_bound < unweighted_bound


def check_resonant_slice():
    gamma = F(1, 19)
    # Choose a rational center in the unit coordinate interval independently
    # of the fixed other coordinates. The conditional slope is exact.
    for index, coefficient in ((1, 2), (3, -2), (9, 7)):
        center = F(5, 13)
        slope = F(coefficient, index**8)
        divisor = 1 + index**12 * coefficient**2
        half_width = gamma / (divisor * abs(slope))
        left, right = max(0, center - half_width), min(1, center + half_width)
        assert left < right
        assert right - left <= 2 * gamma * index**8 / (divisor * abs(coefficient))
        if right < 1:
            assert abs(slope * (right - center)) == gamma / divisor


if __name__ == "__main__":
    check_truncation()
    check_weighted_box()
    check_resonant_slice()
    print("Exact rational truncation, anisotropic volume, and conditional interval checks passed")
