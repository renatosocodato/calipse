# CALIPSE reproducibility capsule

The capsule accompanies *Calibration in Peak-Normalized Spectral Exclusion*. It contains the analytic inputs, Python scripts for the certificates and figures, Lean 4 definitions and proofs, the revised manuscript source, and the checks used for the private release. The mechanical source family comes from Moment Margin v1.0.0, commit `6ae39f500ee5ef03c9816a92eed8eb536ccb11f9`. The inputs needed below are included.

Check the release downloads with `shasum -a 256 -c SHA256SUMS`. Run the following commands from the extracted capsule root.

## Lean proofs

```sh
cd lean
awk '/^import Mathlib\./ {print $2}' ./*.lean | sort -u | xargs lake exe cache get
bash verify.sh --fresh
cd ..
```

[Lean setup and verification](lean/README.md) lists the pinned dependencies and the scope of the kernel replay. The [assumption map](revisao_lean/pressupostos/ASSUMPTIONS.md) distinguishes the hypotheses of the measurement protocol from the proofs that use them.

## Numerical certificates and figures

Run the exact calculations with Python 3.

```sh
python3 -B certify_calibration.py | diff -u calibration_certificate.json -
python3 -B certify_family.py | diff -u family_certificate.json -
python3 -B certify_additive_calibration.py | diff -u additive_calibration_certificate.json -
python3 -B certify_five_readings.py | diff -u five_reading_certificate.json -
python3 -B certify_trace_sensitivity.py | diff -u trace_sensitivity_certificate.json -
python3 -B certify_precision_budget.py | diff -u precision_budget_certificate.json -
python3 -B verify_calibration_readouts.py | diff -u calibration_curve_readouts.json -
python3 -B revisao_lean/pressupostos/verify_assumptions.py | diff -u revisao_lean/pressupostos/independent_checks.json -
```

Use Matplotlib for the figures, and Pandoc and XeLaTeX to render the manuscript. The supplied figure files also permit rendering before rerunning the plot scripts.

```sh
python3 -B plot_peak_information.py
python3 -B plot_calibration_power.py
python3 -B plot_design_limits.py
sh render_calipse.sh
```

All inputs are analytic. The power and risk figures apply to the stated measurement laws.

## Cross-check the data sent to the plots

After building Lean, run `python3 -B revisao_lean/alinhamento/verify_figure_bounds.py` from the capsule root. This verifies the Figure 1 power bracket and the Figure 3 noise widths, lower staircase and 18 calibration SD endpoints against the compiled Lean statements. Matplotlib is required to load the plot generators. See the [claim-to-proof map](revisao_lean/alinhamento/CLAIMS.md).
