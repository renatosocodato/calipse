import CalipsePower
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF

namespace Calipse

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

def upperTest (c x : ℝ) : ℝ := if c < x then 1 else 0

def uniformDensity (l u x : ℝ) : ℝ :=
  if x ∈ Icc l u then (u - l)⁻¹ else 0

theorem upperTest_sign {d₀ d₁ test k c : ℝ} {x : ℝ}
    (ht : test ∈ Icc (0 : ℝ) 1)
    (hl : x ≤ c → d₁ ≤ k*d₀) (hu : c < x → k*d₀ ≤ d₁) :
    0 ≤ (upperTest c x - test) * (d₁ - k*d₀) := by
  by_cases hx : c < x
  · rw [upperTest, if_pos hx]
    exact mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (hu hx))
  · rw [upperTest, if_neg hx]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.1)
      (sub_nonpos.mpr (hl (le_of_not_gt hx)))

/-- Ordered uniform supports. This is the nonsaturated case. When the cutoff
lies below the alternative's lower endpoint, its power is already one. -/
theorem ordered_uniform_sign {l₀ u₀ l₁ u₁ c : ℝ}
    (h₀ : l₀ < u₀) (h₁ : l₁ < u₁)
    (hl : l₀ ≤ l₁) (hu : u₀ ≤ u₁) (hc₁ : l₁ ≤ c) (hc₀ : c ≤ u₀)
    (x test : ℝ) (ht : test ∈ Icc (0 : ℝ) 1) :
    0 ≤ (upperTest c x - test) *
      (uniformDensity l₁ u₁ x - ((u₀-l₀)/(u₁-l₁)) * uniformDensity l₀ u₀ x) := by
  have he : (u₀-l₀)/(u₁-l₁) * (u₀-l₀)⁻¹ = (u₁-l₁)⁻¹ := by
    field_simp [sub_ne_zero.mpr h₀.ne', sub_ne_zero.mpr h₁.ne']
  have hk : 0 ≤ (u₀-l₀)/(u₁-l₁) := div_nonneg (sub_nonneg.mpr h₀.le) (sub_nonneg.mpr h₁.le)
  apply upperTest_sign ht
  · intro hx
    by_cases h : x ∈ Icc l₁ u₁
    · have h' : x ∈ Icc l₀ u₀ := ⟨hl.trans h.1, hx.trans hc₀⟩
      simp only [uniformDensity, if_pos h, if_pos h', he, le_refl]
    · rw [uniformDensity, if_neg h]
      apply mul_nonneg hk
      unfold uniformDensity
      split <;> positivity
  · intro hx
    by_cases h : x ∈ Icc l₀ u₀
    · have h' : x ∈ Icc l₁ u₁ := ⟨hc₁.trans hx.le, h.2.trans hu⟩
      simp only [uniformDensity, if_pos h, if_pos h', he, le_refl]
    · rw [uniformDensity, if_neg h, mul_zero]
      unfold uniformDensity
      split <;> positivity

theorem uniform_density_nonneg {l u : ℝ} (h : l ≤ u) (x : ℝ) :
    0 ≤ uniformDensity l u x := by
  unfold uniformDensity
  split
  · exact inv_nonneg.mpr (sub_nonneg.mpr h)
  · exact le_rfl

/-- The area under the uniform density above the cutoff, including cutoffs
below or above the support. -/
theorem uniform_tail_is_integral (p cutoff : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ x, upperTest cutoff x * uniformDensity (p-b) (p+b) x) = uniformTail p b cutoff := by
  let l := p-b
  let u := p+b
  let U := Ioi cutoff ∩ Icc l u
  have hm : MeasurableSet U := measurableSet_Ioi.inter measurableSet_Icc
  have hcmp : (fun x => upperTest cutoff x * uniformDensity l u x) =
      U.indicator (fun _ => (u-l)⁻¹) := by
    funext x
    by_cases h₁ : cutoff < x <;> by_cases h₂ : x ∈ Icc l u <;>
      simp [upperTest, uniformDensity, U, h₁, h₂]
  change (∫ x, upperTest cutoff x * uniformDensity l u x) = _
  rw [hcmp, integral_indicator_const _ hm, smul_eq_mul, measureReal_def]
  have hvol : volume U = ENNReal.ofReal (u - max l cutoff) := by
    apply le_antisymm
    · have hsub : U ⊆ Icc (max l cutoff) u := fun x hx => ⟨max_le hx.2.1 hx.1.le, hx.2.2⟩
      exact (measure_mono hsub).trans_eq Real.volume_Icc
    · have hsub : Ioc (max l cutoff) u ⊆ U := fun x hx =>
        ⟨(le_max_right l cutoff).trans_lt hx.1,
          ⟨(le_max_left l cutoff).trans hx.1.le, hx.2⟩⟩
      exact Real.volume_Ioc.symm.le.trans (measure_mono hsub)
  rw [hvol, ENNReal.toReal_ofReal', show u-l = 2*b by dsimp [l,u]; ring]
  unfold uniformTail
  by_cases h₁ : cutoff ≤ l
  · rw [max_eq_left h₁]
    have hlen : u-l = 2*b := by dsimp [u,l]; ring
    rw [hlen, max_eq_left (by positivity : 0 ≤ 2*b), mul_inv_cancel₀ (by positivity : 2*b ≠ 0)]
    have hratio : 1 ≤ (p+b-cutoff)/(2*b) :=
      (le_div_iff₀ (by positivity)).mpr (by dsimp [l] at h₁; linarith)
    rw [min_eq_left hratio, max_eq_right zero_le_one]
  · have hlc := le_of_not_ge h₁
    rw [max_eq_right hlc]
    by_cases h₂ : cutoff ≤ u
    · rw [max_eq_left (sub_nonneg.mpr h₂), ← div_eq_mul_inv]
      have hratio : (p+b-cutoff)/(2*b) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by dsimp [l] at hlc; linarith)
      have hpos : 0 ≤ (p+b-cutoff)/(2*b) := div_nonneg (sub_nonneg.mpr h₂) (by positivity)
      rw [min_eq_right hratio, max_eq_right hpos]
    · have hvalue : (p+b-cutoff)/(2*b) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h₂)) (by positivity)
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h₂)), zero_mul,
        min_eq_right (hvalue.trans zero_le_one), max_eq_left hvalue]

#print axioms uniform_tail_is_integral

def gaussianSlope (p A v x : ℝ) : ℝ := ((x-p)^2 - (x-A)^2)/(2*v)

theorem gaussian_likelihood_factor (p A : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal A v x = Real.exp (gaussianSlope p A v x) * gaussianPDFReal p v x := by
  unfold gaussianPDFReal gaussianSlope
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem gaussianSlope_monotone {p A v : ℝ} (h : p ≤ A) (hv : 0 < v) :
    Monotone (gaussianSlope p A v) := by
  intro x y hxy
  unfold gaussianSlope
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2*v)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hxy)]

/-- The equal-variance Gaussian model orders the threshold by likelihood
ratio at every real calibration, including tails outside the rival mean. -/
theorem gaussian_density_sign (p A : ℝ) (v : ℝ≥0) (c x test : ℝ)
    (hp : p ≤ A) (hv : 0 < v) (ht : test ∈ Icc (0 : ℝ) 1) :
    0 ≤ (upperTest c x - test) *
      (gaussianPDFReal A v x -
        Real.exp (gaussianSlope p A v c) * gaussianPDFReal p v x) := by
  apply upperTest_sign ht
  · intro h
    rw [gaussian_likelihood_factor p A]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (gaussianSlope_monotone hp (by exact_mod_cast hv) h))
      (gaussianPDFReal_nonneg ..)
  · intro h
    rw [gaussian_likelihood_factor p A]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (gaussianSlope_monotone hp (by exact_mod_cast hv) h.le))
      (gaussianPDFReal_nonneg ..)

/-- The Gaussian threshold in the instrument units and its standardized
distance from the target mean. -/
theorem gaussian_standardized_cutoff (p A z : ℝ) {b : ℝ} (hb : b ≠ 0) :
    (p+b*z-A)/b = z-(A-p)/b := by
  field_simp
  ring

def normalLaw : Measure ℝ := gaussianReal 0 1

/-- The measured tail for a location-scale standard-normal calibration. -/
theorem normal_tail_location_scale (p c : ℝ) {b : ℝ} (hb : 0 < b) :
    (normalLaw.map (fun x => p + b*x)) (Ioi c) = normalLaw (Ioi ((c-p)/b)) := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioi]
  rw [div_lt_iff₀ hb, mul_comm x b]
  constructor <;> intro h <;> linarith

theorem standard_normal_reflection (u : ℝ) :
    normalLaw (Ioi u) = normalLaw (Iio (-u)) := by
  have he : normalLaw.map (fun x => -x) = normalLaw := by
    simp [normalLaw, gaussianReal_map_neg]
  calc
    _ = (normalLaw.map (fun x => -x)) (Ioi u) := by rw [he]
    _ = _ := by
      rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
      apply congrArg normalLaw
      ext x
      change u < -x ↔ x < -u
      constructor <;> intro h <;> linarith

theorem standard_normal_tail_cdf (u : ℝ) :
    (normalLaw (Ioi u)).toReal = cdf normalLaw (-u) := by
  haveI : IsProbabilityMeasure normalLaw := by unfold normalLaw; infer_instance
  rw [standard_normal_reflection, cdf_eq_real, measureReal_def]
  haveI : NullSingletonClass normalLaw := nullSingletonClass_gaussianReal (by norm_num)
  have he : Iio (-u) ∪ {-u} = Iic (-u) := by
    ext x
    simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Iic]
    constructor
    · rintro (h | rfl)
      · exact h.le
      · exact le_rfl
    · exact lt_or_eq_of_le
  rw [← he]
  apply congrArg ENNReal.toReal
  apply le_antisymm (measure_mono Set.subset_union_left)
  exact (measure_union_le _ _).trans (by simp)

/-- Under Gaussian calibration the target right-tail probability, evaluated
at a standardized rival cutoff, is Φ((A-P)/b - z). -/
theorem gaussian_power_at_cutoff (p A z : ℝ) {b : ℝ} (hb : 0 < b) :
    ((normalLaw.map (fun x => A + b*x)) (Ioi (p+b*z))).toReal =
      cdf normalLaw ((A-p)/b-z) := by
  rw [normal_tail_location_scale _ _ hb, gaussian_standardized_cutoff _ _ _ hb.ne',
    standard_normal_tail_cdf]
  congr 1
  ring

#print axioms normal_tail_location_scale
#print axioms standard_normal_tail_cdf
#print axioms gaussian_power_at_cutoff

#print axioms ordered_uniform_sign
#print axioms gaussian_likelihood_factor
#print axioms gaussian_density_sign
#print axioms gaussian_standardized_cutoff

end
end Calipse
