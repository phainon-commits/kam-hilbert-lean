"""Finite remote probes for the Bruno radius argument and critical weights."""

from fractions import Fraction as Q
import math


def envelope(points, cutoff):
    return max((cost for mass, cost in points if mass <= cutoff), default=Q(0))


def tail_ratio(points, cutoff):
    return max(cost / max(mass, cutoff) for mass, cost in points)


def loss_cost(points, loss):
    return max(Q(0), *(cost - loss * mass for mass, cost in points))


def check_radius_duality():
    points = tuple((Q(mass), Q(cost)) for mass, cost in
                   ((1, 4), (4, 9), (9, 13), (25, 26), (80, 57), (256, 135)))
    for n in range(14):
        cutoff = Q(3, 2)**n
        loss = tail_ratio(points, cutoff) + 1 / cutoff
        assert loss_cost(points, loss) <= envelope(points, cutoff)
        assert loss_cost(points, loss) == max(
            Q(0), *(envelope(points, mass) - loss * mass for mass, _ in points)
        )
    sample_losses = tuple(Q(1, n + 2)**2 for n in range(14))
    cost_bound = max(loss_cost(points, loss) / 2**n
                     for n, loss in enumerate(sample_losses))
    for n, loss in enumerate(sample_losses):
        assert tail_ratio(points, Q(4)**n) <= loss + cost_bound / 2**n
    print("Exact finite cutoff-envelope and reverse-radius inequalities")


def check_prefix_modes():
    for p in (0.0, 1.0, 1.25, 2.0):
        for support in (4, 16, 64, 256, 1024):
            mass = sum((1 + math.log(j))**2 * math.log(math.e + math.log(j))**p
                       for j in range(1, support + 1))
            log_product = sum(math.log1p(j**12) for j in range(1, support + 1))
            ratio = (log_product * (1 + math.log(mass))
                     * math.log(math.e + math.log(mass))**p / mass)
            assert 0.01 < ratio < 1000, (p, support, ratio)
            derivative = sum(j**8 for j in range(1, support + 1))
            assert math.log(derivative) <= math.log(mass) + 8 * math.sqrt(mass)
    print("20 prefix-mode probes for the arithmetic and derivative envelopes")


def check_logarithmic_newton():
    budgets = tuple(Q(1 + (n + 1)**3) for n in range(15))
    total = sum(value / 2**(n + 1) for n, value in enumerate(budgets))
    maximum = max(value / 2**n for n, value in enumerate(budgets))
    negative_log_error = total + maximum + 4
    for n, step_budget in enumerate(budgets):
        assert step_budget - negative_log_error <= -4 * 2**n
        negative_log_error = 2 * negative_log_error - step_budget
        assert negative_log_error >= (maximum + 4) * 2**(n + 1)
    print("15 exact finite Newton-budget recurrence steps")


if __name__ == "__main__":
    check_radius_duality()
    check_prefix_modes()
    check_logarithmic_newton()
