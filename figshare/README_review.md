# CALIPSE reproducibility materials

Calibration in Peak-Normalized Spectral Exclusion

This collection contains analytic inputs, exact arithmetic certificates, plotting code and Lean 4 proofs. No specimen measurements or individual records enter the calculations. All probabilities depend on the measurement laws in the paper.

## Run the numerical checks

Extract the entire archive. From the extracted root on macOS or Linux, use Python 3.10 or later. Run the following in a fresh environment. The exact calculations use the standard library. The figures were produced with Matplotlib 3.10.8.

    python3 -m pip install matplotlib==3.10.8
    python3 -B reproduce.py

The script checks file hashes, reconstructs the rational moment inputs and all seven result files, evaluates the reference decisions and writes the three figures as PDFs and PNGs under figures/. No network access is needed for the numerical calculations once Matplotlib is installed. Printed numbers are fractions or probabilities unless a percent sign is shown.

## Data and figure guide

The time grid is j times the reading interval h. The dimensionless step scale is kappa = k sqrt(h). The reference scale is 1, the relative reading error half-width is 0.0001 and the maximum false-exclusion probability is 0.05. Intervals of decimal strings give outward bounds. Calibration SD is expressed relative to the target plateau. Half-width and SD are distinct.

* Figure 1 uses four_moment_intervals.json, family_certificate.json, additive_calibration_certificate.json and five_reading_certificate.json. verify_reference.py separates the conservative window, observed box and optimal prespecified window. At the reference calibration the optimal four-reading power rounds to 43.49%. The observable test guarantees at least 42.62%. The five-reading width is sufficient.
* Figure 2 uses family_certificate.json and calibration_curve_readouts.json. calibration_certificate.json supplies the relative calibration reference. The three step scales are 0.5, 1 and 2. Interpolated curves illustrate the bounds.
* Figure 3 uses trace_sensitivity_certificate.json and precision_budget_certificate.json. The transition near 0.1377% concerns certification by the Schur bound. The intervals in panel b bracket the calibration SD threshold for 80% power.
* The interval arithmetic library in intervals/ supplies rational enclosures for the half-order response. The numeric checks compare parsed JSON, preserving all rational and decimal strings.

## Formal proofs

Install Elan and use the pinned toolchain and Mathlib revision in lean/. This step downloads dependencies and may require considerable disk space. Run from the extracted root.

    cd lean
    awk '/^import Mathlib\./ {print $2}' ./*.lean | sort -u | xargs lake exe cache get
    bash verify.sh --fresh
    cd ..
    python3 -B verify_figure_bounds.py

The checker compares 90 theorem signatures to lean/statements.txt and checks the transitive axioms. The last command checks the plotted overlap margin, power bounds, trace widths and 18 calibration specifications. Section S3 of the supplement describes the scope. The interval overlap argument and its combination with independent calibration to attain the optimum are proved in Section S2.4. The measurement assumptions are hypotheses.
