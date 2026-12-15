"""Certify a five-reading ratio rule without calibration for the reference step."""

from fractions import Fraction
from itertools import product
import json

from certify_calibration import DELTA
from certify_family import step_box
from fcaa_source.moment_intervals import I, det3, outward


def hankel_leading_minors(z):
    increments = [right - left for left, right in zip(z, z[1:])]
    matrix = [[increments[i + j] for j in range(3)] for i in range(3)]
    first = matrix[0][0]
    second = first * matrix[1][1] - matrix[0][1] * matrix[0][1]
    return (first, second, det3(matrix))


def main():
    reads = [I(*bounds) for bounds in step_box(Fraction(1), count=5)]
    normalized = [value / reads[-1] for value in reads[:-1]]
    one_trace_radius = 2 * DELTA / (1 - DELTA)
    two_trace_radius = 2 * one_trace_radius
    def minimum_minors(radius):
        all_minors = []
        for signs in product((-1, 1), repeat=4):
            corner = [value + sign * radius
                      for value, sign in zip(normalized, signs, strict=True)]
            all_minors.append(hankel_leading_minors([I(0), *corner, I(1)]))
        return [min(value.lo for value in column) for column in zip(*all_minors)]

    lower_minors = minimum_minors(two_trace_radius)
    assert min(lower_minors) > 0
    left, right = DELTA, Fraction("0.00015")
    assert min(minimum_minors(4 * right / (1 - right))) <= 0
    for _ in range(14):
        probe = (left + right) / 2
        if min(minimum_minors(4 * probe / (1 - probe))) > 0:
            left = probe
        else:
            right = probe

    print(json.dumps({
        "kappa": "1",
        "readings": 5,
        "max_relative_trace_error": str(DELTA),
        "normalized_radius_for_one_trace": str(one_trace_radius),
        "certified_null_free_radius": str(two_trace_radius),
        "vertices_checked": 16,
        "limit_of_positive_definite_box_certificate": [
            outward(I(left))[0], outward(I(right))[1],
        ],
        "lower_leading_minors_at_vertices": [outward(I(x))[0] for x in lower_minors],
        "max_false_exclusion_risk": 0,
        "power_for_half_order_target": 1,
    }, indent=2))


if __name__ == "__main__":
    main()
