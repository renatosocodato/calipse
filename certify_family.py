"""Reproduce the finite CALIPSE comparison within the FCAA half-order family."""

from fractions import Fraction
import json

from certify_calibration import ALPHA, DELTA, bounds, power, rounded_out
from fcaa_source.moment_intervals import (
    I,
    atan_reciprocal,
    erf_series,
    exp_integer,
    sqrt_interval,
)

SCALES = ("0.5", "1", "2")
CALIBRATION_ERRORS = ("0.1", "0.25", "0.5")


def step_box(scale, count=4):
    """Enclose 1 - exp(kappa² j) erfc(sqrt(kappa² j)) using the FCAA series."""
    pi = 16 * atan_reciprocal(5) - 4 * atan_reciprocal(239)
    sqrt_pi = sqrt_interval(pi)
    readings = []
    for j in range(1, count + 1):
        time = scale**2 * j
        erf = 2 * sqrt_interval(I(time)) / sqrt_pi * erf_series(time)
        value = 1 - exp_integer(time) * (1 - erf)
        readings.append((value.lo, value.hi))
    return readings


def interval(lower, upper):
    return [rounded_out(lower), rounded_out(upper, upper=True)]


def certificate(scale_label):
    target = step_box(Fraction(scale_label))
    p_lower, p_upper = bounds(target)
    noise_factor = (1 + DELTA) / (1 - DELTA)
    rival_box = [(lo / noise_factor, hi * noise_factor) for lo, hi in target]
    _, p_cap = bounds(rival_box)
    assert 0 < p_lower <= p_upper <= p_cap < 1

    gains = {}
    for value in CALIBRATION_ERRORS:
        error = Fraction(value)
        gains[value] = {
            "zero_trace_noise": interval(
                power(p_upper, error) - ALPHA, power(p_lower, error) - ALPHA
            ),
            "bounded_trace_noise": interval(
                power(p_cap, error) - ALPHA, power(p_lower, error) - ALPHA
            ),
        }
    max_eta = (1 - p_cap) / (1 + (1 - 2 * ALPHA) * p_cap)
    return {
        "kappa": scale_label,
        "endpoint_mass": interval(1 - p_upper, 1 - p_lower),
        "largest_enclosed_null_plateau": rounded_out(p_cap, upper=True),
        "full_power_for_eta_up_to_at_least": rounded_out(max_eta),
        "gain_by_calibration_half_width": gains,
    }


def main():
    print(json.dumps({
        "false_exclusion_ceiling": str(ALPHA),
        "relative_trace_error": str(DELTA),
        "time_design": "j*h, j=1..4; kappa=k*sqrt(h)",
        "parent_source_commit": "6ae39f500ee5ef03c9816a92eed8eb536ccb11f9",
        "cases": [certificate(scale) for scale in SCALES],
    }, indent=2))


if __name__ == "__main__":
    main()
