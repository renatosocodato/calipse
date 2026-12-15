#!/usr/bin/env python3
"""Check that the values used to draw Figures 1 and 3 equal the Lean claims."""

from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from plot_design_limits import (
    SCHUR_CORNER_WIDTH_PERCENT,
    TRACE_POWER_LOWER,
    TRACE_POWER_UPPER,
    TRACE_WIDTHS_PERCENT,
    load_certificate,
    rounded_precision_interval,
)
from plot_peak_information import FOUR_READING_POWER_BOUNDS


def main():
    checks = [
        "import CalipseSpecifications",
        "open Calipse",
    ]
    cases = load_certificate("precision_budget_certificate.json")["cases"]
    laws = ("uniform-relative", "uniform-additive", "gaussian-additive")
    for scale, case in enumerate(cases):
        for law, key in enumerate(laws):
            lo, hi = rounded_precision_interval(case["threshold_sd_percent_of_target"][key])
            for endpoint, value in (("Lo", lo), ("Hi", hi)):
                checks.append(
                    f"example : plottedPrecision{endpoint} {scale} {law} = ({value}/100 : ℚ)"
                    " := by decide +kernel"
                )

    expected_first_lower, expected_upper = FOUR_READING_POWER_BOUNDS
    if TRACE_WIDTHS_PERCENT[:2] != (0, 0.01) or TRACE_POWER_LOWER[-1] != 0.05:
        raise ValueError("Figure 3 must use the four-reading width and the nominal risk baseline.")
    if TRACE_POWER_LOWER[:2] != (expected_first_lower, expected_first_lower):
        raise ValueError("Figure 3 must use the four-reading lower bound at widths up to 0.01%.")
    if TRACE_POWER_UPPER != expected_upper:
        raise ValueError("Figures 1 and 3 must share the same upper bound.")
    checks.extend([
        f"example : ({expected_first_lower} : ℝ) ≤ uniformTail 1 (1/4)"
        " (additiveCutoff (noisyFamilyCap 1) (1/4) (1/20)) := reference_figure_one_bounds.1",
        "example : uniformTail 1 (1/4) (additiveCutoff (exactFamilyLo 1) (1/4) (1/20))"
        f" ≤ ({expected_upper} : ℝ) := reference_figure_one_bounds.2",
        f"example : referenceTraceWidth 0 = ({TRACE_WIDTHS_PERCENT[2]}/100 : ℚ) := by decide +kernel",
        f"example : referenceTraceWidth 2 = ({SCHUR_CORNER_WIDTH_PERCENT}/100 : ℚ) := by decide +kernel",
        f"example : referenceTraceWidth 1 = ({TRACE_WIDTHS_PERCENT[3]}/100 : ℚ) := by decide +kernel",
        "example : uniformTail 1 (1/4) (additiveCutoff (referenceTraceCap 0) (1/4) (1/20))"
        f" = ({TRACE_POWER_LOWER[2]} : ℝ) := reference_sensitivity_power_levels.1",
        "example : uniformTail 1 (1/4) (additiveCutoff (referenceTraceCap 1) (1/4) (1/20))"
        f" = ({TRACE_POWER_LOWER[3]} : ℝ) := reference_sensitivity_power_levels.2",
    ])
    with tempfile.TemporaryDirectory(prefix="calipse-figure-bounds-") as work:
        source = Path(work) / "FigureBounds.lean"
        source.write_text("\n".join(checks) + "\n", encoding="utf-8")
        subprocess.run(["lake", "env", "lean", str(source)], cwd=ROOT / "lean", check=True)
    print("Lean checked the Figure 1 bracket and Figure 3 widths, staircase and 18 SD endpoints.")


if __name__ == "__main__":
    main()
