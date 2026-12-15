"""Propagate the FCAA plateau enclosures to additive-uniform power bounds."""

from fractions import Fraction
import json
from pathlib import Path

from certify_family import interval

HERE = Path(__file__).resolve().parent


def gain(gap, relative_half_width, alpha):
    """Power above alpha under a common absolute calibration half-width."""
    return min(1 - alpha, max(Fraction(0), gap / (2 * relative_half_width)))


def additive_case(case, alpha):
    gap_lower, gap_upper = map(Fraction, case["endpoint_mass"])
    cap_gap = 1 - Fraction(case["largest_enclosed_null_plateau"])
    assert 0 < cap_gap <= gap_lower <= gap_upper < 1

    results = {}
    for value, relative in case["gain_by_calibration_half_width"].items():
        eta = Fraction(value)
        additive_lower = gain(cap_gap, eta, alpha)
        additive_upper = gain(gap_upper, eta, alpha)
        relative_lower, relative_upper = map(Fraction, relative["bounded_trace_noise"])
        assert 0 <= additive_lower <= additive_upper <= 1 - alpha
        assert 0 <= relative_lower <= relative_upper <= 1 - alpha
        results[value] = {
            "zero_trace_noise": interval(gain(gap_lower, eta, alpha), additive_upper),
            "bounded_trace_noise": interval(additive_lower, additive_upper),
            "relative_calibration_bounded_trace_noise": relative["bounded_trace_noise"],
        }

    return {
        "kappa": case["kappa"],
        "optimal_full_power_half_width_threshold_bracket": interval(
            cap_gap / (2 * (1 - alpha)), gap_upper / (2 * (1 - alpha))
        ),
        "gain_by_target_relative_half_width": results,
    }


def main():
    family = json.loads((HERE / "family_certificate.json").read_text())
    alpha = Fraction(family["false_exclusion_ceiling"])
    print(json.dumps({
        "false_exclusion_ceiling": family["false_exclusion_ceiling"],
        "relative_trace_error": family["relative_trace_error"],
        "calibration_law": "C=P+b*V; V uniform on [-1,1]; b fixed across true plateaus",
        "half_width_units": "b/A, with A the target plateau",
        "source": "family_certificate.json",
        "cases": [additive_case(case, alpha) for case in family["cases"]],
    }, indent=2))


if __name__ == "__main__":
    main()
