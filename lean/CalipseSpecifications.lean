import CalipseNormalData
import CalipseFamilyData

/-! Numerical implications of the rounded plateau bounds at five-percent
false-exclusion risk. All percentages in the conclusions are proportions. -/
namespace Calipse

open CaputoRational MeasureTheory ProbabilityTheory

noncomputable section

def gaussianBracketPower (p s z : ℝ) : ℝ := cdf normalLaw ((1-p)/s-z)

def uniformBracketPower (relative : Bool) (p s : ℝ) : ℝ :=
  if relative then min 1 (1/20 + (1-p)*(1/(2*Real.sqrt 3*s)+9/20))
  else min 1 (1/20 + (1-p)/(2*Real.sqrt 3*s))

local notation "cap" => (0.81189362 : ℝ)
local notation "peak" => (0.80756776 : ℝ)

theorem reference_plateau_constants :
    noisyFamilyCap 1 = 0.81189362 ∧ exactFamilyLo 1 = 0.80756776 := by
  constructor <;> rfl

/-- The reference plateau enclosure suffices for the uniform-window
overlap condition and for rounding the attained power to 43.49%. -/
theorem reference_uniform_window_margin (p : ℝ)
    (hp : exactFamilyLo 1 ≤ p) (hP : p ≤ exactFamilyHi 1) :
    2*(noisyFamilyCap 1-p) ≤ (1/20 : ℝ)*(9999/10001) ∧
      0.43485 < (1/20 : ℝ)+2*(1-p) ∧ (1/20 : ℝ)+2*(1-p) < 0.43495 := by
  have hp0 : (0.80756776 : ℝ) ≤ p := hp
  have hp1 : p ≤ (0.80756778 : ℝ) := hP
  obtain ⟨hc, _⟩ := reference_plateau_constants
  rw [hc]
  constructor
  · linarith
  constructor <;> linarith

/-- The same endpoint comparison applies to every admissible SD farther
away from the threshold, by monotonicity of the calibration CDF. -/
theorem gaussian_power_decreases_with_sd {p s₁ s₂ : ℝ} (z : ℝ)
    (hp : p ≤ 1) (hs : 0 < s₁) (h : s₁ ≤ s₂) :
    gaussianBracketPower p s₂ z ≤ gaussianBracketPower p s₁ z := by
  unfold gaussianBracketPower
  exact standard_cdf_strictMono.monotone (sub_le_sub_right
    (div_le_div_of_nonneg_left (sub_nonneg.mpr hp) hs h) z)

theorem uniform_power_decreases_with_sd (relative : Bool) {p s₁ s₂ : ℝ}
    (hp : p ≤ 1) (hs : 0 < s₁) (h : s₁ ≤ s₂) :
    uniformBracketPower relative p s₂ ≤ uniformBracketPower relative p s₁ := by
  have hh : 2*Real.sqrt 3*s₁ ≤ 2*Real.sqrt 3*s₂ :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have hh₁ : 0 < 2*Real.sqrt 3*s₁ := by positivity
  have hdiv := div_le_div_of_nonneg_left (sub_nonneg.mpr hp) hh₁ hh
  have hinv := div_le_div_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1) hh₁ hh
  cases relative
  · exact min_le_min_left _ (add_le_add_right hdiv _)
  · exact min_le_min_left _ (add_le_add_right
      (mul_le_mul_of_nonneg_left (add_le_add_left hinv _) (sub_nonneg.mpr hp)) _)

theorem gaussian_figure_ranges {z : ℝ} (hz : cdf normalLaw z = 0.95) :
    (0.7150 : ℝ) ≤ gaussianBracketPower cap 0.085 z ∧
    gaussianBracketPower peak 0.085 z ≤ 0.7321 ∧
    0.3640 ≤ gaussianBracketPower cap 0.145 z ∧
    gaussianBracketPower peak 0.145 z ≤ 0.3754 := by
  obtain ⟨hl,hu⟩ := gaussian_quantile_95_bracket hz
  have h₁ : (0.715036835235 : ℝ) ≤ cdf normalLaw 0.56816 := (normal_check 5).1
  have h₂ : cdf normalLaw 0.61906 ≤ (0.732061583468 : ℝ) := (normal_check 6).2
  have h₃ : cdf normalLaw 0.34757 ≤ (0.635918430164 : ℝ) := (normal_check 7).2
  have h₄ : (0.624655123595 : ℝ) ≤ cdf normalLaw 0.31773 := (normal_check 8).1
  unfold gaussianBracketPower
  refine ⟨?_,?_,?_,?_⟩
  · have h := standard_cdf_strictMono.monotone
      (show (0.56816 : ℝ) ≤ (1-cap)/0.085-z by linarith)
    linarith
  · have h := standard_cdf_strictMono.monotone
      (show (1-peak)/0.085-z ≤ (0.61906 : ℝ) by linarith)
    linarith
  · rw [show (1-cap)/(0.145 : ℝ)-z = -(z-(1-cap)/0.145) by ring, standard_cdf_reflect]
    have h := standard_cdf_strictMono.monotone
      (show z-(1-cap)/0.145 ≤ (0.34757 : ℝ) by linarith)
    linarith
  · rw [show (1-peak)/(0.145 : ℝ)-z = -(z-(1-peak)/0.145) by ring, standard_cdf_reflect]
    have h := standard_cdf_strictMono.monotone
      (show (0.31773 : ℝ) ≤ z-(1-peak)/0.145 by linarith)
    linarith

theorem gaussian_80_percent_sd {z : ℝ} (hz : cdf normalLaw z = 0.95) :
    (0.8 : ℝ) ≤ gaussianBracketPower cap 0.0756 z ∧
    gaussianBracketPower peak 0.0774 z < 0.8 ∧
    gaussianBracketPower peak 0.08 z < 0.8 := by
  obtain ⟨hl,hu⟩ := gaussian_quantile_95_bracket hz
  have h₁ : (0.800475249865 : ℝ) ≤ cdf normalLaw 0.84332 := (normal_check 9).1
  have h₂ : cdf normalLaw 0.84136 ≤ (0.799926856508 : ℝ) := (normal_check 10).2
  have h₃ : cdf normalLaw 0.76055 ≤ (0.776537053027 : ℝ) := (normal_check 11).2
  unfold gaussianBracketPower
  refine ⟨?_,?_,?_⟩
  · have h := standard_cdf_strictMono.monotone
      (show (0.84332 : ℝ) ≤ (1-cap)/0.0756-z by linarith)
    linarith
  · have h := standard_cdf_strictMono.monotone
      (show (1-peak)/0.0774-z ≤ (0.84136 : ℝ) by linarith)
    linarith
  · have h := standard_cdf_strictMono.monotone
      (show (1-peak)/0.08-z ≤ (0.76055 : ℝ) by linarith)
    linarith

private theorem sqrt_three_tight : (1.7320508 : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.7320509 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hn := Real.sqrt_nonneg (3 : ℝ)
  constructor
  · apply (sq_le_sq₀ (by norm_num) hn).mp
    rw [h]
    norm_num
  · apply (sq_le_sq₀ hn (by norm_num)).mp
    rw [h]
    norm_num

theorem additive_uniform_figure_ranges :
    (0.6888 : ℝ) ≤ uniformBracketPower false cap 0.085 ∧
    uniformBracketPower false peak 0.085 ≤ 0.7036 ∧
    0.4244 ≤ uniformBracketPower false cap 0.145 ∧
    uniformBracketPower false peak 0.145 ≤ 0.4332 := by
  obtain ⟨hl,hu⟩ := sqrt_three_tight
  unfold uniformBracketPower
  simp only [Bool.false_eq_true, if_false]
  refine ⟨le_min (by norm_num) ?_, (min_le_right ..).trans ?_,
    le_min (by norm_num) ?_, (min_le_right ..).trans ?_⟩
  all_goals
    rw [add_comm (1/20 : ℝ)]
    first
    | rw [← sub_le_iff_le_add]
      apply (le_div_iff₀ (by positivity)).mpr
    | rw [← le_sub_iff_add_le]
      apply (div_le_iff₀ (by positivity)).mpr
    linarith

theorem uniform_80_percent_sd :
    (0.8 : ℝ) ≤ uniformBracketPower true cap 0.0816 ∧
    uniformBracketPower true peak 0.0838 < 0.8 ∧
    0.8 ≤ uniformBracketPower false cap 0.0724 ∧
    uniformBracketPower false peak 0.0741 < 0.8 ∧
    0.8 ≤ uniformBracketPower true cap 0.08 ∧
    uniformBracketPower false peak 0.08 < 0.8 := by
  obtain ⟨hl,hu⟩ := sqrt_three_tight
  have hR (p s : ℝ) :
      1/20 + (1-p)*(1/(2*Real.sqrt 3*s)+9/20) =
        (1-p)/(2*Real.sqrt 3*s) + (1/20 + (1-p)*(9/20)) := by
    simp only [div_eq_mul_inv]
    ring
  unfold uniformBracketPower
  simp only [Bool.false_eq_true, if_false, if_true, hR]
  refine ⟨le_min (by norm_num) ?_, (min_le_right ..).trans_lt ?_,
    le_min (by norm_num) ?_, (min_le_right ..).trans_lt ?_,
    le_min (by norm_num) ?_, (min_le_right ..).trans_lt ?_⟩
  all_goals
    try rw [add_comm (1/20 : ℝ)]
    first
    | rw [← sub_le_iff_le_add]
      apply (le_div_iff₀ (by positivity)).mpr
    | rw [← lt_sub_iff_add_lt]
      apply (div_lt_iff₀ (by positivity)).mpr
    linarith

theorem reference_figure_one_bounds :
    (0.4262 : ℝ) ≤ uniformTail 1 (1/4) (additiveCutoff (noisyFamilyCap 1) (1/4) (1/20)) ∧
    uniformTail 1 (1/4) (additiveCutoff (exactFamilyLo 1) (1/4) (1/20)) ≤ (0.4349 : ℝ) := by
  obtain ⟨hc, hp⟩ := reference_plateau_constants
  rw [hc, hp]
  constructor <;> rw [additive_uniform_power (by norm_num) (by norm_num) (by norm_num)] <;> norm_num

theorem reference_sensitivity_power_levels :
    uniformTail 1 (1/4) (additiveCutoff (referenceTraceCap 0) (1/4) (1/20)) =
      (0.26628 : ℝ) ∧
    uniformTail 1 (1/4) (additiveCutoff (referenceTraceCap 1) (1/4) (1/20)) =
      (0.050004 : ℝ) := by
  constructor
  · have hh : (referenceTraceCap 0 : ℝ) = 0.89186 := by rfl
    rw [hh, additive_uniform_power (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · have hh : (referenceTraceCap 1 : ℝ) = 0.999998 := by rfl
    rw [hh, additive_uniform_power (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- Figure 3b endpoints in units of target SD divided by its plateau.
The outer index is the FCAA step scale and the inner index is the law
(relative uniform, additive uniform, additive Gaussian). -/
def plottedPrecisionLo : Fin 3 → Fin 3 → ℚ :=
  ![![0.1536,0.1239,0.1295], ![0.0816,0.0724,0.0756], ![0.0410,0.0385,0.0403]]

def plottedPrecisionHi : Fin 3 → Fin 3 → ℚ :=
  ![![0.1568,0.1260,0.1317], ![0.0838,0.0741,0.0774], ![0.0428,0.0401,0.0419]]

theorem plotted_uniform_80_percent_sd (k : Fin 3) :
    (0.8 : ℝ) ≤ uniformBracketPower true (noisyFamilyCap k) (plottedPrecisionLo k 0) ∧
    uniformBracketPower true (exactFamilyLo k) (plottedPrecisionHi k 0) < 0.8 ∧
    0.8 ≤ uniformBracketPower false (noisyFamilyCap k) (plottedPrecisionLo k 1) ∧
    uniformBracketPower false (exactFamilyLo k) (plottedPrecisionHi k 1) < 0.8 := by
  obtain ⟨hl,hu⟩ := sqrt_three_tight
  have hiL : (1.7320509 : ℝ)⁻¹ ≤ (Real.sqrt 3)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by norm_num)).2 hu
  have hiU : (Real.sqrt 3)⁻¹ ≤ (1.7320508 : ℝ)⁻¹ :=
    (inv_le_inv₀ (by norm_num) (by positivity)).2 hl
  norm_num at hiL hiU
  fin_cases k <;>
    norm_num [uniformBracketPower, noisyFamilyCap, exactFamilyLo,
      plottedPrecisionLo, plottedPrecisionHi, Matrix.cons_val_zero, Matrix.cons_val_succ,
      le_min_iff, min_lt_iff]
  all_goals
    refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [div_eq_mul_inv, mul_inv_rev]
    norm_num
    linarith

theorem plotted_gaussian_80_percent_sd (k : Fin 3) {z : ℝ} (hz : cdf normalLaw z = 0.95) :
    (0.8 : ℝ) ≤ gaussianBracketPower (noisyFamilyCap k) (plottedPrecisionLo k 2) z ∧
    gaussianBracketPower (exactFamilyLo k) (plottedPrecisionHi k 2) z < 0.8 := by
  obtain ⟨hl,hu⟩ := gaussian_quantile_95_bracket hz
  have hL : cdf normalLaw 0.84162123 < (0.8 : ℝ) :=
    (show cdf normalLaw 0.84162123 ≤ (0.799999999000 : ℝ) from (normal_check 2).2).trans_lt
      (by norm_num)
  have hU : (0.8 : ℝ) ≤ cdf normalLaw 0.84162124 :=
    (by norm_num : (0.8 : ℝ) ≤ 0.800000001799).trans (normal_check 3).1
  unfold gaussianBracketPower
  constructor
  · refine hU.trans (standard_cdf_strictMono.monotone ?_)
    fin_cases k <;> norm_num [noisyFamilyCap, plottedPrecisionLo, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> linarith
  · refine (standard_cdf_strictMono.monotone ?_).trans_lt hL
    fin_cases k <;> norm_num [exactFamilyLo, plottedPrecisionHi, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> linarith

#print axioms gaussian_figure_ranges
#print axioms additive_uniform_figure_ranges
#print axioms gaussian_80_percent_sd
#print axioms uniform_80_percent_sd

end
end Calipse
