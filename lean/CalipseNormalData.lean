import CalipseNormalIntegral
import CalipseScaledInputs
import CalipseCrossings

/-! Exact rational CDF checks for the Gaussian calibration law, including
the two normal quantiles used throughout the manuscript. -/
namespace Calipse

open CaputoRational MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

noncomputable section

structure NormalCheck where
  x : ℚ
  factorLower : ℚ
  factorUpper : ℚ
  lower : ℚ
  upper : ℚ

def normalChecks : Fin 14 → NormalCheck := ![
  ⟨1.64485362, 1.312403308178703186991, 1.312403308178703186992, 0.949999999283, 0.949999999284⟩,
  ⟨1.64485363, 1.312403316157548795020, 1.312403316157548795021, 0.950000000314, 0.950000000315⟩,
  ⟨0.84162123, 0.671516585460917328340, 0.671516585460917328341, 0.799999998999, 0.799999999000⟩,
  ⟨0.84162124, 0.671516593439762936368, 0.671516593439762936369, 0.800000001799, 0.800000001800⟩,
  ⟨0.35514, 0.283360722923529602487, 0.283360722923529602488, 0.638757644219, 0.638757644220⟩,
  ⟨0.56816, 0.453326092065755980596, 0.453326092065755980597, 0.715036835235, 0.715036835236⟩,
  ⟨0.61906, 0.493938416210621827211, 0.493938416210621827212, 0.732061583467, 0.732061583468⟩,
  ⟨0.34757, 0.277320736798251911743, 0.277320736798251911744, 0.635918430163, 0.635918430164⟩,
  ⟨0.31773, 0.253511861503894409523, 0.253511861503894409524, 0.624655123595, 0.624655123596⟩,
  ⟨0.84332, 0.672872007816272411920, 0.672872007816272411921, 0.800475249865, 0.800475249866⟩,
  ⟨0.84136, 0.671308154077098795823, 0.671308154077098795824, 0.799926856507, 0.799926856508⟩,
  ⟨0.76055, 0.606831102718619246414, 0.606831102718619246415, 0.776537053026, 0.776537053027⟩,
  ⟨3, 2.393653682408596067639, 2.393653682408596067640, 0.998650101968, 0.998650101969⟩,
  ⟨1.54485, 1.232611963756306545031, 1.232611963756306545032, 0.938808725038, 0.938808725039⟩]

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 100000 in
theorem normal_check (i : Fin 14) :
    let row := normalChecks i
    (row.lower : ℝ) ≤ cdf normalLaw (row.x : ℝ) ∧
      cdf normalLaw (row.x : ℝ) ≤ (row.upper : ℝ) := by
  let row := normalChecks i
  let q : ℚ := row.x^2/2
  have hx : 0 ≤ (row.x : ℝ) := by fin_cases i <;> norm_num [row, normalChecks]
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hN : q < ((40 : ℕ) : ℚ) + 1 := by fin_cases i <;> decide +kernel
  have hf : factorBounds q row.factorLower row.factorUpper := by
    unfold factorBounds
    fin_cases i <;> decide +kernel
  let E := erfInterval q row.factorLower row.factorUpper 40 hq hN (by decide) hf
  have hval := erf_interval_value q row.factorLower row.factorUpper 40 hq hN (by decide) hf
  have hroot : Real.sqrt (q : ℝ) = (row.x : ℝ)/Real.sqrt 2 := by
    push_cast [q]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hx]
  have hc := standard_cdf_erf_of_nonneg (row.x : ℝ)
  rw [← hroot, ← hval] at hc
  have hLo : 2*row.lower-1 ≤ E.lo := by
    fin_cases i <;> simp only [E, erf_interval_lo] <;> decide +kernel
  have hHi : E.hi ≤ 2*row.upper-1 := by
    fin_cases i <;> simp only [E, erf_interval_hi] <;> decide +kernel
  have hl : 2*(row.lower : ℝ)-1 ≤ (E.lo : ℝ) := by exact_mod_cast hLo
  have hh : (E.hi : ℝ) ≤ 2*(row.upper : ℝ)-1 := by exact_mod_cast hHi
  constructor <;> linarith [E.lower, E.upper]

private theorem cdf_exceeds {x y : ℝ} (h : x ≤ y) :
    cdf normalLaw x ≤ cdf normalLaw y := standard_cdf_strictMono.monotone h

private theorem cdf_strictly_below_one (x : ℝ) : cdf normalLaw x < 1 := by
  exact (standard_cdf_strictMono (show x < x+1 by linarith)).trans_le (cdf_le_one (μ := normalLaw) _)

/-- The reference Gaussian cutoffs come from the actual Gaussian measure. -/
theorem gaussian_quantile_95 :
    ∃! z : ℝ, cdf normalLaw z = (0.95 : ℝ) := by
  have hL : cdf normalLaw 1.64485362 ≤ (0.949999999284 : ℝ) := (normal_check 0).2
  have hU : (0.950000000314 : ℝ) ≤ cdf normalLaw 1.64485363 := (normal_check 1).1
  have hC : Continuous (fun t => cdf normalLaw t) :=
    continuous_iff_continuousAt.mpr fun x => (standard_cdf_hasDerivAt x).continuousAt
  have ht : (0.95 : ℝ) ∈ Set.Icc (cdf normalLaw 1.64485362) (cdf normalLaw 1.64485363) := by
    constructor <;> linarith
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc (by norm_num : (1.64485362 : ℝ) ≤ 1.64485363)
    hC.continuousOn ht
  exact ⟨z,hz,fun w hw => standard_cdf_strictMono.injective (hw.trans hz.symm)⟩

theorem gaussian_quantile_95_bracket {z : ℝ} (hz : cdf normalLaw z = 0.95) :
    (1.64485362 : ℝ) < z ∧ z < 1.64485363 := by
  have hL : cdf normalLaw 1.64485362 ≤ (0.949999999284 : ℝ) := (normal_check 0).2
  have hU : (0.950000000314 : ℝ) ≤ cdf normalLaw 1.64485363 := (normal_check 1).1
  constructor
  · apply standard_cdf_strictMono.lt_iff_lt.mp
    rw [hz]
    linarith
  · apply standard_cdf_strictMono.lt_iff_lt.mp
    rw [hz]
    linarith

theorem gaussian_quantile_80_bracket {z : ℝ} (hz : cdf normalLaw z = 0.80) :
    (0.84162123 : ℝ) < z ∧ z < 0.84162124 := by
  have hL : cdf normalLaw 0.84162123 ≤ (0.799999999000 : ℝ) := (normal_check 2).2
  have hU : (0.800000001799 : ℝ) ≤ cdf normalLaw 0.84162124 := (normal_check 3).1
  constructor
  · apply standard_cdf_strictMono.lt_iff_lt.mp
    rw [hz]
    linarith
  · apply standard_cdf_strictMono.lt_iff_lt.mp
    rw [hz]
    linarith

def additiveContrast (z u : ℝ) : ℝ :=
  cdf normalLaw (u-z) - min 1 (1/20 + u/(2*Real.sqrt 3))

private theorem sqrt_three_bounds : (1.732 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.733 := by
  have hs : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (3 : ℝ)
  constructor <;> nlinarith

theorem reference_additive_contrast_at_two {z : ℝ} (hz : cdf normalLaw z = 0.95) :
    0 < additiveContrast z 2 := by
  obtain ⟨_,hU⟩ := gaussian_quantile_95_bracket hz
  obtain ⟨hS,_⟩ := sqrt_three_bounds
  have hs : 0 < 2*Real.sqrt 3 := by positivity
  have hR : (0.638757644219 : ℝ) ≤ cdf normalLaw 0.35514 := (normal_check 4).1
  have h := cdf_exceeds (show (0.35514 : ℝ) ≤ 2-z by linarith)
  have hcut : (2 : ℝ)/(2*Real.sqrt 3) ≤ 0.578 :=
      (div_le_iff₀ hs).mpr (by linarith)
  unfold additiveContrast
  rw [min_eq_right (show (1/20 : ℝ) + 2/(2*Real.sqrt 3) ≤ 1 by linarith)]
  linarith

/-- At reference risk, the additive-uniform and Gaussian exact-trace
power functions have exactly two strictly positive crossings. -/
theorem reference_additive_two_crossings {z : ℝ} (hz : cdf normalLaw z = 0.95) :
    ∃ l r, l ∈ Set.Ioo (0.1 : ℝ) 2 ∧ r ∈ Set.Ioo (2 : ℝ) (2*Real.sqrt 3*(1-1/20)) ∧
      ∀ u > 0, additiveContrast z u = 0 ↔ u = l ∨ u = r := by
  let cap := 2*Real.sqrt 3*(1-1/20)
  obtain ⟨hL,hU⟩ := gaussian_quantile_95_bracket hz
  obtain ⟨hS,hT⟩ := sqrt_three_bounds
  have hs : 0 < 2*Real.sqrt 3 := by positivity
  have hC : Continuous (fun t => cdf normalLaw t) :=
    continuous_iff_continuousAt.mpr fun t => (standard_cdf_hasDerivAt t).continuousAt
  have hcont : Continuous (additiveContrast z) := by
    unfold additiveContrast
    exact (hC.comp (continuous_id.sub continuous_const)).sub
      (continuous_const.min (continuous_const.add (continuous_id.div_const _)))
  have hb : ∀ {u : ℝ}, u < cap → 1/20 + u/(2*Real.sqrt 3) < 1 := by
    intro u hu
    have hh := (div_lt_iff₀ hs).mpr (show u < (1-1/20)*(2*Real.sqrt 3) by
      simpa [cap, mul_comm] using hu)
    linarith
  have hcap : (2 : ℝ) < cap := by dsimp [cap]; linarith
  have hzero : additiveContrast z 0 = 0 := by
    unfold additiveContrast
    rw [zero_sub, standard_cdf_reflect, hz, zero_div]
    norm_num
  have hneg : additiveContrast z 0.1 < 0 := by
    have hlt : (0.1 : ℝ) < cap := (by norm_num : (0.1 : ℝ) < 2).trans hcap
    have hR : (0.938808725038 : ℝ) ≤ cdf normalLaw 1.54485 := (normal_check 13).1
    have h := cdf_exceeds (show (1.54485 : ℝ) ≤ z - 0.1 by linarith)
    have hcut : (0.027 : ℝ) ≤ 0.1/(2*Real.sqrt 3) :=
      (le_div_iff₀ hs).mpr (by linarith)
    unfold additiveContrast
    rw [min_eq_right (hb hlt).le, show (0.1 : ℝ)-z = -(z-0.1) by ring, standard_cdf_reflect]
    linarith
  have hpos := reference_additive_contrast_at_two hz
  have hsat (u : ℝ) (hu : cap ≤ u) : additiveContrast z u < 0 := by
    have hh := (le_div_iff₀ hs).mpr (show (1-1/20)*(2*Real.sqrt 3) ≤ u by
      simpa [cap, mul_comm] using hu)
    unfold additiveContrast
    rw [min_eq_left (show 1 ≤ 1/20 + u/(2*Real.sqrt 3) by linarith)]
    exact sub_neg.mpr (cdf_strictly_below_one _)
  have hD (u : ℝ) (hu : u < cap) :
      deriv (additiveContrast z) u =
        (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(u-z)^2/2) - (2*Real.sqrt 3)⁻¹ := by
    have hh := ((standard_cdf_hasDerivAt (u-z)).comp u
      ((hasDerivAt_id u).sub_const z)).sub
        ((((hasDerivAt_id u).div_const (2*Real.sqrt 3))).const_add (1/20 : ℝ))
    have he : HasDerivAt (additiveContrast z) _ u := hh.congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hu] with t ht
      change additiveContrast z t = cdf normalLaw (t-z) - (1/20 + t/(2*Real.sqrt 3))
      unfold additiveContrast
      rw [min_eq_right (hb ht).le])
    simpa [gaussianPDFReal, one_div, mul_comm, id] using he.deriv
  apply additive_contrast_two_crossings hcont (by norm_num) (by norm_num) hcap hzero hneg hpos hsat
  intro x y w _ hxy hyw hw hx' hy' hw'
  rw [hD x (hxy.trans (hyw.trans hw))] at hx'
  rw [hD y (hyw.trans hw)] at hy'
  rw [hD w hw] at hw'
  exact bell_slope_has_no_three_zeros (by positivity : (Real.sqrt (2*Real.pi))⁻¹ ≠ 0)
    hxy hyw hx' hy' hw'

#print axioms gaussian_quantile_95
#print axioms gaussian_quantile_95_bracket
#print axioms gaussian_quantile_80_bracket
#print axioms reference_additive_two_crossings

#print axioms normal_check

end
end Calipse
