"""Reproduce the exact-rational calibration-power certificate for four reads."""

from fractions import Fraction
from itertools import product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ALPHA = Fraction("0.05")
DELTA = Fraction("0.0001")
ETA_GRID = ("0", "0.001", "0.005", "0.01", "0.02", "0.05", "0.1", "0.25", "0.5", "0.9")


def schur_terms(reads):
    q1, q2, q3, q4 = reads
    d0, d1, d2, d3 = q1, q2 - q1, q3 - q2, q4 - q3
    return d0, d1, d0 - d1, d1 - d2, d2 - d3


def plateau_and_weights(reads):
    v0, v1, a, b, c = schur_terms(reads)
    determinant = a * c - b * b
    if a <= 0 or determinant <= 0:
        raise ValueError("The Schur block is not positive definite on the box.")
    w0 = (c * v0 - b * v1) / determinant
    w1 = (a * v1 - b * v0) / determinant
    return v0 * w0 + v1 * w1, (w0, w1)


def affine_lower_bound(reads, weights):
    v0, v1, a, b, c = schur_terms(reads)
    w0, w1 = weights
    return 2 * (v0 * w0 + v1 * w1) - (a * w0**2 + 2 * b * w0 * w1 + c * w1**2)


def bounds(box):
    midpoint = [(lo + hi) / 2 for lo, hi in box]
    _, weights = plateau_and_weights(midpoint)
    corners = list(product(*box))
    return (
        min(affine_lower_bound(corner, weights) for corner in corners),
        max(plateau_and_weights(corner)[0] for corner in corners),
    )


def power(plateau, calibration_error):
    if calibration_error == 0:
        return Fraction(1)
    cutoff = plateau * (1 + (1 - 2 * ALPHA) * calibration_error)
    return min(Fraction(1), (1 + calibration_error - cutoff) / (2 * calibration_error))


def rounded_out(value, upper=False, places=12):
    scale = 10**places
    scaled = value * scale
    integer = -((-scaled.numerator) // scaled.denominator) if upper else (
        scaled.numerator // scaled.denominator
    )
    whole, fractional = divmod(integer, scale)
    return f"{whole}.{fractional:0{places}d}"


def main():
    source = json.loads((HERE / "fcaa_four_moment_intervals.json").read_text())
    target = [
        (1 - Fraction(hi), 1 - Fraction(lo))
        for lo, hi in source["moment_intervals"][1:]
    ]
    p0_lower, p0_upper = bounds(target)
    factor = (1 + DELTA) / (1 - DELTA)
    rival_box = [(lo / factor, hi * factor) for lo, hi in target]
    _, p_upper = bounds(rival_box)
    assert 0 < p0_lower <= p0_upper <= p_upper < 1

    table = []
    for value in ETA_GRID:
        eta = Fraction(value)
        lower = power(p_upper, eta)
        upper = power(p0_lower, eta)
        assert ALPHA <= lower <= upper <= 1
        table.append({
            "eta": value,
            "power_lower": rounded_out(lower),
            "power_upper": rounded_out(upper, upper=True),
            "gain_lower": rounded_out(lower - ALPHA),
            "gain_upper": rounded_out(upper - ALPHA, upper=True),
        })

    full_power_limit = (1 - p_upper) / (1 + (1 - 2 * ALPHA) * p_upper)
    print(json.dumps({
        "alpha": str(ALPHA),
        "relative_trace_error": str(DELTA),
        "plateau_matching_target_bracket": [
            rounded_out(p0_lower),
            rounded_out(p0_upper, upper=True),
        ],
        "rival_plateau_upper": rounded_out(p_upper, upper=True),
        "full_power_for_eta_up_to_at_least": rounded_out(full_power_limit),
        "power_and_gain_brackets": table,
    }, indent=2))


if __name__ == "__main__":
    main()
