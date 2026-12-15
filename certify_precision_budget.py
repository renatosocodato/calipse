"""Certify a calibration-SD design threshold at 80% optimal power."""

from fractions import Fraction
import json
from pathlib import Path

from fcaa_source.moment_intervals import I, atan_reciprocal, erf_series, outward, sqrt_interval

HERE = Path(__file__).resolve().parent
POWER_TARGET = Fraction("0.80")


def main():
    source = json.loads((HERE / "family_certificate.json").read_text())
    alpha = Fraction(source["false_exclusion_ceiling"])
    pi = 16 * atan_reciprocal(5) - 4 * atan_reciprocal(239)
    sqrt_2pi = sqrt_interval(2 * pi)
    sqrt_3 = sqrt_interval(I(3))

    def normal_cdf(x):
        return I(Fraction(1, 2)) + I(x) / sqrt_2pi * erf_series(x * x / 2)

    z_risk = I("1.644853626951", "1.644853626952")
    z_power = I("0.841621233572", "0.841621233574")
    assert normal_cdf(z_risk.lo).hi < 1 - alpha < normal_cdf(z_risk.hi).lo
    assert normal_cdf(z_power.lo).hi < POWER_TARGET < normal_cdf(z_power.hi).lo

    def threshold(gap, law):
        target_gain = POWER_TARGET - alpha
        if law == "uniform-relative":
            denominator = 2 * sqrt_3 * (target_gain - (Fraction(1, 2) - alpha) * gap)
        elif law == "uniform-additive":
            denominator = 2 * sqrt_3 * target_gain
        else:
            denominator = z_risk + z_power
        return I(gap) / denominator

    cases = []
    for case in source["cases"]:
        gap_sufficient = 1 - Fraction(case["largest_enclosed_null_plateau"])
        gap_necessary = Fraction(case["endpoint_mass"][1])
        limits = {}
        for law in ("uniform-relative", "uniform-additive", "gaussian-additive"):
            guaranteed = threshold(gap_sufficient, law).lo
            necessary = threshold(gap_necessary, law).hi
            assert 0 < guaranteed <= necessary < 1 / sqrt_3.hi
            limits[law] = outward(100 * I(guaranteed, necessary), 6)
        cases.append({"kappa": case["kappa"], "threshold_sd_percent_of_target": limits})

    central = cases[1]["threshold_sd_percent_of_target"]
    demo_sd_percent = Fraction(8)
    assert demo_sd_percent < Fraction(central["uniform-relative"][0])
    assert demo_sd_percent > Fraction(central["uniform-additive"][1])
    assert demo_sd_percent > Fraction(central["gaussian-additive"][1])
    print(json.dumps({
        "false_exclusion_ceiling": str(alpha),
        "desired_optimal_power": str(POWER_TARGET),
        "relative_trace_error_half_width": source["relative_trace_error"],
        "bracket_meaning": (
            "At or below the left endpoint the desired power is guaranteed; "
            "above the right endpoint it is unattainable under the stated law."
        ),
        "cases": cases,
    }, indent=2))


if __name__ == "__main__":
    main()
