#!/usr/bin/env python3
"""Exact independent checks of the acquisition and coupling assumptions."""
from fractions import Fraction as Q
from itertools import product
import json


def ratios(trace):
    maximum = max(trace)
    return tuple(value / maximum for value in trace) if maximum else (Q(0),) * len(trace)


def hankel_det(sequence):
    zero_prefixed = (Q(0),) + sequence
    a, b, c, d, e = (right - left for left, right in zip(zero_prefixed, sequence))
    return a * (c * e - d * d) - b * (b * e - c * d) + c * (b * d - c * c)


def uniform_spectrum_benchmark():
    # Integrate x**j directly under the uniform probability measure on [0,1].
    means = [1 - Q(1, j + 1) for j in range(5)]
    d = [right - left for left, right in zip(means, means[1:])]
    a, b, c = [left - right for left, right in zip(d, d[1:])]
    plateau = (c * d[0] ** 2 - 2 * b * d[0] * d[1] + a * d[1] ** 2) / (a * c - b * b)
    cutoff = plateau + Q(1, 4) * (1 - 2 * Q(1, 20))
    target_area = (Q(5, 4) - cutoff) / Q(1, 2)
    assert (plateau, target_area) == (Q(8, 9), Q(49, 180))
    return {"rival_plateau": str(plateau), "additive_calibration_power": str(target_area)}


def five_reading_null():
    nodes = (Q(1, 4), Q(3, 4))
    trace = tuple(sum(1 - x**j for x in nodes) for j in range(1, 6))
    shape = ratios(trace)
    assert hankel_det(shape) == 0
    delta = Q("0.00011875549")
    radius = 2 * delta / (1 - delta)
    distances = []
    for signs in product((-1, 1), repeat=5):
        reading = tuple(value * (1 + delta * sign) for value, sign in zip(trace, signs))
        observed = ratios(reading)
        distance = max(abs(a - b) for a, b in zip(observed, shape))
        assert distance <= radius
        distances.append(distance)
    return {"corners_with_compatible_singular_mean": len(distances),
            "worst_normalized_distance_as_fraction_of_bound": str(max(distances) / radius)}


def dependence_witnesses():
    # U1,U2 are independent continuous uniforms. The event ratio > 1/2
    # is U1 > U2. If calibration uses +U1 or -U1, integrate the relevant
    # lengths (u+1)/2 in the square [-1,1]^2.
    def area(left, right):
        return (right**2 - left**2) / 8 + (right - left) / 4

    positive, negative = area(Q(0), Q(1)), area(Q(-1), Q(0))
    assert (positive, negative) == (Q(3, 8), Q(1, 8))
    # With a positive coupling the upper 5% calibration tail is known
    # from the trace alone. The conditional tail probability is then one.
    alpha = Q(1, 20)
    assert (1 - Q(9, 10)) / 2 == alpha

    # For identical absolute means, a known additive scale and V=U1,
    # C-b*U1 equals the true plateau under both members of the pair.
    for u in (-1, Q(-1, 2), 0, Q(1, 2), 1):
        for plateau in (Q(4, 5), Q(1)):
            y = Q(3, 5) * (1 + u / Q(10_000))
            recovered_u = (y / Q(3, 5) - 1) * 10_000
            c = plateau + u / Q(4)
            assert c - recovered_u / Q(4) == plateau
    return {"shared_marginals_distinct_ratio_calibration_event": [str(positive), str(negative)],
            "calibration_tail_marginal_and_conditional": [str(alpha), "1"],
            "dependent_same_trace_rule_pair": {"risk": "0", "power": "1"}}


def scale_and_coverage_witnesses():
    low, high = (Q(1), Q(2)), (Q(2), Q(4))
    assert ratios(low) == ratios(high)
    assert ratios(tuple(x + 1 for x in low))[0] == Q(2, 3)
    assert ratios(tuple(x + 1 for x in high))[0] == Q(3, 5)
    supports = [sorted(ratios((a + eps, b))[0] for eps in (Q(-1, 4), Q(1, 4)))
                for a, b in (low, high)]
    assert not set(supports[0]).intersection(supports[1])
    # Disjoint rejection mechanisms can exhaust the sum bound exactly.
    tail, outside, reject = {0}, {1}, {0, 1}
    assert reject <= tail | outside and len(reject) == len(tail) + len(outside)
    return {"unknown_baseline_ratios": ["2/3", "3/5"],
            "fixed_additive_error_ratio_supports": [[str(v) for v in x] for x in supports],
            "disjoint_tail_and_coverage_failure_bound_attained": True}


if __name__ == "__main__":
    print(json.dumps({"uniform_spectrum_check": uniform_spectrum_benchmark(),
                      "five_reading_null": five_reading_null(),
                      "dependence": dependence_witnesses(),
                      "scale_and_coverage": scale_and_coverage_witnesses()}, indent=2))
