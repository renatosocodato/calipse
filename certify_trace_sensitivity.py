"""Audit where the doubled-box plateau certificate stops giving strict gain."""

from fractions import Fraction
import json
from pathlib import Path

from certify_calibration import ALPHA, bounds, rounded_out

HERE = Path(__file__).resolve().parent


def plateau_cap(target, delta):
    """Upper bound over a box containing every compatible null mean."""
    ratio = (1 + delta) / (1 - delta)
    rival_box = [(lo / ratio, hi * ratio) for lo, hi in target]
    try:
        _, cap = bounds(rival_box)
    except ValueError:
        return None
    return cap


def main():
    source = json.loads((HERE / "fcaa_four_moment_intervals.json").read_text())
    target = [
        (1 - Fraction(hi), 1 - Fraction(lo))
        for lo, hi in source["moment_intervals"][1:]
    ]
    eta = Fraction("0.25")
    rows = []
    for label in ("0.0001", "0.001", "0.0025", "0.004", "0.005"):
        cap = plateau_cap(target, Fraction(label))
        gap = max(0, 1 - cap) if cap is not None else 0
        uniform_gain = min(1 - ALPHA, gap / (2 * eta))
        rows.append({
            "relative_trace_error_half_width": label,
            "plateau_cap_over_target": rounded_out(cap, upper=True) if cap is not None else None,
            "lower_additive_uniform_gain": rounded_out(uniform_gain),
        })

    left, right = Fraction("0.0001"), Fraction("0.01")
    assert plateau_cap(target, left) < 1
    assert (cap := plateau_cap(target, right)) is None or cap >= 1
    for _ in range(16):
        probe = (left + right) / 2
        cap = plateau_cap(target, probe)
        if cap is not None and cap < 1:
            left = probe
        else:
            right = probe

    print(json.dumps({
        "kappa": "1",
        "alpha": str(ALPHA),
        "additive_uniform_calibration_half_width_at_target": str(eta),
        "range_where_this_certificate_ceases_to_prove_strict_gain": [
            rounded_out(left),
            rounded_out(right, upper=True),
        ],
        "not_a_boundary_on_true_optimal_power": True,
        "finite_cases": rows,
    }, indent=2))


if __name__ == "__main__":
    main()
