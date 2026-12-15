import CalipseLaws
import CaputoErfIdentity

/-! The exact Gaussian CDF connects the calibration measure to the same
integral-defined error function used in the half-order response. -/
namespace Calipse

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

private instance : IsProbabilityMeasure normalLaw := by
  unfold normalLaw
  infer_instance

theorem standard_cdf_zero : cdf normalLaw 0 = 1/2 := by
  have hc := measureReal_add_measureReal_compl
    (μ := normalLaw) (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ)))
  have ht : normalLaw.real (Ioi (0 : ℝ)) = cdf normalLaw 0 := by
    simpa [measureReal_def] using standard_normal_tail_cdf 0
  rw [compl_Iic, ← cdf_eq_real normalLaw 0, ht, probReal_univ] at hc
  linarith

theorem standard_cdf_difference (a b : ℝ) (hab : a ≤ b) :
    cdf normalLaw b - cdf normalLaw a = ∫ t in a..b, gaussianPDFReal 0 1 t := by
  have hdis : Disjoint (Iic a) (Ioc a b) := by
    refine Set.disjoint_left.mpr fun _ h₁ h₂ => ?_
    exact (not_lt_of_ge h₁) h₂.1
  have hU : Iic a ∪ Ioc a b = Iic b := by
    ext t
    simp only [mem_union, mem_Iic, mem_Ioc]
    constructor
    · rintro (h | ⟨_,h⟩)
      · exact h.trans hab
      · exact h
    · intro h
      by_cases ht : t ≤ a
      · exact Or.inl ht
      · exact Or.inr ⟨lt_of_not_ge ht,h⟩
  have hsum := measureReal_union (μ := normalLaw) hdis measurableSet_Ioc
  rw [hU, ← cdf_eq_real, ← cdf_eq_real] at hsum
  rw [intervalIntegral.integral_of_le hab]
  have hInt : normalLaw.real (Ioc a b) = ∫ t in Ioc a b, gaussianPDFReal 0 1 t := by
    rw [measureReal_def, normalLaw, gaussianReal_apply_eq_integral 0 (by norm_num : (1:ℝ≥0) ≠ 0),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc (fun t _ => gaussianPDFReal_nonneg ..))]
  linarith

theorem standard_cdf_integral (x : ℝ) :
    cdf normalLaw x = 1/2 + ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t := by
  rcases le_total 0 x with hx | hx
  · have h := standard_cdf_difference 0 x hx
    rw [standard_cdf_zero] at h
    linarith
  · have h := standard_cdf_difference x 0 hx
    rw [standard_cdf_zero, intervalIntegral.integral_symm (f := gaussianPDFReal 0 1) 0 x] at h
    linarith

theorem standard_cdf_hasDerivAt (x : ℝ) :
    HasDerivAt (fun t => cdf normalLaw t) (gaussianPDFReal 0 1 x) x := by
  have hc : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right (a := 0)
    (hc.intervalIntegrable _ x) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact (hd.const_add (1/2 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall standard_cdf_integral)

theorem standard_cdf_strictMono : StrictMono (fun t => cdf normalLaw t) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(standard_cdf_hasDerivAt x).deriv]
  exact gaussianPDFReal_pos 0 1 x (by norm_num)

theorem standard_cdf_reflect (x : ℝ) : cdf normalLaw (-x) = 1 - cdf normalLaw x := by
  have hc := measureReal_add_measureReal_compl
    (μ := normalLaw) (measurableSet_Iic : MeasurableSet (Iic x))
  rw [compl_Iic, ← cdf_eq_real normalLaw x, probReal_univ] at hc
  change _ + (normalLaw (Ioi x)).toReal = _ at hc
  rw [standard_normal_tail_cdf] at hc
  linarith

theorem standard_cdf_erf_of_nonneg (x : ℝ) :
    cdf normalLaw x = (1 + CaputoErfIdentity.erf (x/Real.sqrt 2)) / 2 := by
  let a := Real.sqrt (2 : ℝ)
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have hs : a^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hsub := intervalIntegral.mul_integral_comp_mul_left
    (a := (0 : ℝ)) (b := x) (f := fun t : ℝ => Real.exp (-(t^2))) a⁻¹
  simp only [mul_zero] at hsub
  have he (t : ℝ) : -((a⁻¹*t)^2) = -(t^2)/2 := by
    rw [mul_pow, inv_pow, hs]
    ring
  simp_rw [he] at hsub
  rw [mul_comm a⁻¹ x, ← div_eq_mul_inv] at hsub
  have hpdf : (fun t => gaussianPDFReal 0 1 t) =
       fun t => (a * Real.sqrt Real.pi)⁻¹ * Real.exp (-(t^2)/2) := by
    funext t
    simp [gaussianPDFReal, a, Real.sqrt_mul (show (0:ℝ) ≤ 2 by norm_num)]
  have hc := standard_cdf_integral x
  rw [hpdf, intervalIntegral.integral_const_mul] at hc
  unfold CaputoErfIdentity.erf
  change _ = (1 + (2/Real.sqrt Real.pi) *
      (∫ t in (0 : ℝ)..x/a, Real.exp (-(t^2))))/2
  rw [← hsub]
  calc
    cdf normalLaw x = 1/2 + (a*Real.sqrt Real.pi)⁻¹ *
        (∫ t in (0 : ℝ)..x, Real.exp (-(t^2)/2)) := by linarith
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

#print axioms standard_cdf_zero
#print axioms standard_cdf_strictMono
#print axioms standard_cdf_reflect
#print axioms standard_cdf_erf_of_nonneg

end
end Calipse
