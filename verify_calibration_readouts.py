"""Certify the uniform/Gaussian comparisons reported next to Figure 1."""

from fractions import Fraction
import json
from pathlib import Path

from fcaa_source.moment_intervals import I, atan_reciprocal, erf_series, outward, sqrt_interval

HERE = Path(__file__).resolve().parent


def main():
    source = json.loads((HERE / "family_certificate.json").read_text())
    alpha = Fraction(source["false_exclusion_ceiling"])
    pi = 16 * atan_reciprocal(5) - 4 * atan_reciprocal(239)
    sqrt_2pi = sqrt_interval(2 * pi)
    sqrt_3 = sqrt_interval(I(3))

    def normal_cdf(x):
        return I(Fraction(1, 2)) + I(x) / sqrt_2pi * erf_series(x * x / 2)

    z_lo, z_hi = map(Fraction, ("1.644853626951", "1.644853626952"))
    assert normal_cdf(z_lo).hi < 1 - alpha < normal_cdf(z_hi).lo
    case = next(row for row in source["cases"] if row["kappa"] == "1")
    gap_lo = 1 - Fraction(case["largest_enclosed_null_plateau"])
    gap_hi = Fraction(case["endpoint_mass"][1])

    rows = []
    for label in ("0.085", "0.145"):
        s = Fraction(label)
        gaussian = I(normal_cdf(gap_lo / s - z_hi).lo,
                     normal_cdf(gap_hi / s - z_lo).hi)
        uniform = alpha + I(gap_lo, gap_hi) / (2 * s * sqrt_3)
        gaussian_leads = gaussian.lo > uniform.hi
        uniform_leads = uniform.lo > gaussian.hi
        assert gaussian_leads or uniform_leads
        rows.append({
            "calibration_sd_over_target": label,
            "additive_uniform_power_percent": outward(100 * uniform, 5),
            "additive_gaussian_power_percent": outward(100 * gaussian, 5),
            "higher_power": "gaussian" if gaussian_leads else "uniform",
        })
    assert [row["higher_power"] for row in rows] == ["gaussian", "uniform"]

    gaussian_at_two = I(normal_cdf(2 - z_hi).lo, normal_cdf(2 - z_lo).hi)
    uniform_at_two = alpha + I(1) / sqrt_3
    difference = gaussian_at_two - uniform_at_two
    assert difference.lo > 0
    print(json.dumps({
        "kappa": case["kappa"],
        "false_exclusion_ceiling": source["false_exclusion_ceiling"],
        "trace_error_half_width": source["relative_trace_error"],
        "gaussian_minus_uniform_at_standardized_gap_two": outward(difference, 8),
        "figure_readouts": rows,
    }, indent=2))


if __name__ == "__main__":
    main()
