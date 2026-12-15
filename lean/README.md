# CALIPSE Lean 4 verification

The capsule checks *Calibration in Peak-Normalized Spectral Exclusion* from the stated measurement laws through the finite-sample conclusions. It includes the pinned source of the parent Moment Margin v1.0.0, commit `6ae39f500ee5ef03c9816a92eed8eb536ccb11f9`, under its original licence. The proof checker does not require the FCAA manuscript or its publication.

## Reproduce

Install Elan and use the Lean version in `lean-toolchain`. From this directory, fetch the compiled dependency cache and check the package.

```sh
awk '/^import Mathlib\./ {print $2}' ./*.lean | sort -u | xargs lake exe cache get
bash verify.sh
bash verify.sh --fresh
```

Mathlib and its transitive dependencies are pinned in `lake-manifest.json`. `verify.sh` builds the declarations, checks their transitive axioms and the exact list of 90 checksummed signatures, and replays the local library in Lean's kernel. The wrapper records executable fingerprints and submits a valid and an invalid declaration directly to the kernel. `--fresh` also replays imported declarations. The archive contains source and lockfiles. Build products are generated locally.

## Main statements

| Manuscript | Lean |
|---|---|
| Model and measurement laws | `half_order_constitutive_transfer`, `half_order_zero_initial`, `half_order_measure_infinite_support`, `half_order_mean_from_measure` |
| Peak normalization and decision rule | `recover_trace`, `normalization_error`, `expanded_target_box`, `calibrated_exclusion_risk`, `fixed_window_compound_risk` |
| Matches and stability at arbitrary times | `arbitrary_times_interior_rival`, `normalized_weights_unique`, `normalized_plateau_stable` |
| Endpoint mass and Schur cap | `plateau_gap_variational`, `plateau_from_matching_readings`, `rectangular_schur_cap`, `family_absolute_match`, `family_noisy_compatible_plateau` |
| Equal-risk power comparison | `four_ratio_matched_law`, `fixed_window_power`, `pair_uniform_optimal`, `pair_gaussian_optimal`, strict gains for all three laws |
| Five-reading test | `five_analytic_reading_link`, `caputo_five_pointwise_power_one`, `two_mode_five_pointwise_risk_zero`, `five_target_test_borel`, `five_target_test_factors`, `five_target_test_power`, `five_target_test_risk` |
| Calibration curves and tolerances | `reference_additive_contrast_at_two`, `reference_additive_two_crossings`, `gaussian_figure_ranges`, `additive_uniform_figure_ranges`, `reference_trace_sensitivity_cap`, `reference_trace_sensitivity_witness`, `gaussian_80_percent_sd`, `uniform_80_percent_sd`, monotonicity in SD |

The [statement map](../revisao_lean/ESCOPO.md) records the correspondence to sections and figures. The measurement laws are assumptions of the experiment. The results are conditional on those laws and use analytic inputs.

The [assumption map](../revisao_lean/pressupostos/ASSUMPTIONS.md) links acquisition assumptions to their consequences and counterexamples. Run the independent exact checks from the capsule root with `python3 -B revisao_lean/pressupostos/verify_assumptions.py`. The root [reproduction guide](../CAPSULE.md) describes the archive contents and Python figure workflow.
