import CalipseExperiment
import CalipseAssumptions
import CalipseUniformPlateau
import CalipseFourData
import CalipseFive
import CalipseProduct
import CalipseExponential
import CalipseMomentHull
import CalipseScaledInputs
import CalipseInteriorProbe
import CalipseNormalizedLimit
import CalipseEndpointGap
import CalipseSpectralLaw
import CalipseGain
import CalipseSpecifications
import CalipseConstitutive
import CalipseDecision
import CalipseEnvelope
import Lean.Util.CollectAxioms

/-! Reject unexpected axioms transitively from the statements consumed by
the manuscript. Compiling a file that prints axioms alone would not reject them. -/
open Lean Elab Command

elab "#check_calipse_foundations" : command => do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let roots := #[
    `Calipse.expanded_target_box, `Calipse.normalization_error,
    `Calipse.proportional_pushforward, `Calipse.equal_record_risk_ceiling,
    `Calipse.calibrated_exclusion_risk, `Calipse.calibrated_exclusion_power,
    `Calipse.uniform_probability_rival, `Calipse.matching_plateaus_equal,
    `Calipse.arbitrary_visible_weights_unique, `Calipse.curve_barycenter_interior,
    `Calipse.compact_endpoint_decomposition, `Calipse.curve_frontier_atoms,
    `Calipse.rectangular_schur_cap, `Calipse.reference_box_cap,
    `Calipse.reference_exact_schur_lower, `Calipse.four_read_power_at_caps,
    `Calipse.caputo_five_pointwise_power_one, `Calipse.two_mode_five_pointwise_risk_zero,
    `Calipse.uniform_tail_is_integral, `Calipse.ordered_uniform_sign,
    `Calipse.additive_uniform_power, `Calipse.relative_uniform_power,
    `Calipse.gaussian_density_sign, `Calipse.gaussian_power_at_cutoff,
    `Calipse.independent_record_envelope, `Calipse.randomized_baseline,
    `Calipse.scaled_readout_certificate, `Calipse.exact_family_schur_bracket,
    `Calipse.family_expanded_box_cap, `Calipse.reference_trace_sensitivity_cap,
    `Calipse.reference_trace_sensitivity_witness, `Calipse.plateau_gap_variational,
    `Calipse.arbitrary_times_interior_rival, `Calipse.normalized_weights_unique,
    `Calipse.normalized_plateau_stable, `Calipse.half_order_spectral_integral,
    `Calipse.gaussian_quantile_95, `Calipse.gaussian_quantile_80_bracket,
    `Calipse.reference_additive_two_crossings, `Calipse.gaussian_figure_ranges,
    `Calipse.additive_uniform_figure_ranges, `Calipse.uniform_80_percent_sd,
    `Calipse.gaussian_80_percent_sd, `Calipse.additive_strict_gain,
    `Calipse.relative_strict_gain, `Calipse.gaussian_strict_gain,
    `Calipse.half_order_measure_infinite_support, `Calipse.half_order_mean_from_measure,
    `Calipse.half_order_constitutive_transfer, `Calipse.half_order_zero_initial,
    `Calipse.family_absolute_match, `Calipse.family_noisy_compatible_plateau,
    `Calipse.four_ratio_matched_law, `Calipse.pair_uniform_optimal,
    `Calipse.pair_gaussian_optimal, `Calipse.fixed_window_borel, `Calipse.fixed_window_power,
    `Calipse.fixed_window_compound_risk, `Calipse.five_target_test_borel,
    `Calipse.five_target_test_factors,
    `Calipse.five_target_test_power, `Calipse.five_target_test_risk,
    `Calipse.late_reading_tends_to_plateau, `Calipse.five_analytic_reading_link,
    `Calipse.reference_plateau_constants, `Calipse.gaussian_power_decreases_with_sd,
    `Calipse.uniform_power_decreases_with_sd, `Calipse.reference_additive_contrast_at_two,
    `Calipse.relative_observation_coverage, `Calipse.nonnegative_zero_peak,
    `Calipse.proportional_shared_joint_law, `Calipse.shared_joint_of_independent_marginals,
    `Calipse.independent_trace_event_risk, `Calipse.risk_with_coverage_failure,
    `Calipse.calibration_cutoffs_monotone, `Calipse.four_ratio_matched_joint_law,
    `Calipse.recover_trace, `Calipse.fixed_window_risk_of_expanded_cap, `Calipse.exact_trace_window_risk,
    `Calipse.relative_box_mono, `Calipse.reference_figure_one_bounds, `Calipse.reference_sensitivity_power_levels,
    `Calipse.plotted_uniform_80_percent_sd, `Calipse.plotted_gaussian_80_percent_sd,
    `Calipse.additive_uniform_size, `Calipse.relative_uniform_size, `Calipse.gaussian_size,
    `Calipse.collapsed_gap_forces_small_gain, `Calipse.uniform_window_overlap_controls_size,
    `Calipse.reference_uniform_window_margin]
  for name in roots do
    unless (← getEnv).contains name do
      throwError "Missing audited declaration {name}"
    let dependencies ← Lean.collectAxioms name
    for dependency in dependencies do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {name}"
  logInfo m!"CALIPSE reviewed {roots.size} transitive axiom sets"

#check_calipse_foundations
