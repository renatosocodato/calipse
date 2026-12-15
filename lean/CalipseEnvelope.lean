import CalipseProduct
import CalipseNormalIntegral

/-! Calibration-only upper cuts remain optimal in the simple-pair
comparison even if a competitor uses the entire common noisy trace. -/
namespace Calipse

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section

private theorem density_measurable (l u : ℝ) : Measurable (uniformDensity l u) :=
  Measurable.ite measurableSet_Icc measurable_const measurable_const

private theorem density_integrable (l u : ℝ) : Integrable (uniformDensity l u) := by
  have he : uniformDensity l u = (Icc l u).indicator (fun _ => (u-l)⁻¹) := by
    funext x
    simp [uniformDensity,Set.indicator]
  rw [he]
  rw [integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) enorm_ne_top

theorem independentRecord_eq_prod {X : Type*} [MeasurableSpace X] (ξ : Measure X)
    [IsFiniteMeasure ξ] {d : ℝ → ℝ} (hd : Measurable d) :
    independentRecord ξ d = ξ.prod (volume.withDensity (fun x => ENNReal.ofReal (d x))) := by
  rw [independentRecord, prod_withDensity_right hd.ennreal_ofReal]

theorem pair_uniform_test_tail {X : Type*} [MeasurableSpace X]
    (ξ : Measure X) [IsProbabilityMeasure ξ] (p b c : ℝ) (hb : 0 < b) :
    (∫ z, upperTest c z.2 ∂independentRecord ξ (uniformDensity (p-b) (p+b))) =
      uniformTail p b c := by
  rw [independent_test_integral _ _ (density_measurable ..)
    (uniform_density_nonneg (by linarith : p-b ≤ p+b))]
  have hh := integral_prod_mul (μ := ξ) (ν := (volume : Measure ℝ))
    (fun _ : X => (1 : ℝ)) (fun x => upperTest c x*uniformDensity (p-b) (p+b) x)
  simp only [one_mul,integral_const,probReal_univ,one_smul] at hh
  exact hh.trans (uniform_tail_is_integral p c hb)

theorem pair_uniform_optimal {X : Type*} [MeasurableSpace X]
    (ξ : Measure X) [IsProbabilityMeasure ξ] {p A b₀ b₁ α : ℝ}
    (hb₀ : 0 < b₀) (hb₁ : 0 < b₁)
    (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hl : p-b₀ ≤ A-b₁) (hu : p+b₀ ≤ A+b₁)
    (test : X × ℝ → ℝ) (ht : Measurable test) (htb : ∀ z, test z ∈ Icc (0:ℝ) 1)
    (size : (∫ z, test z ∂independentRecord ξ (uniformDensity (p-b₀) (p+b₀))) ≤ α) :
    (∫ z, test z ∂independentRecord ξ (uniformDensity (A-b₁) (A+b₁))) ≤
      uniformTail A b₁ (additiveCutoff p b₀ α) := by
  let c := additiveCutoff p b₀ α
  have hh : c ≤ p+b₀ := by
    unfold c additiveCutoff
    nlinarith
  have hsize : (∫ z, test z ∂independentRecord ξ (uniformDensity (p-b₀) (p+b₀))) ≤
      ∫ z, upperTest c z.2 ∂independentRecord ξ (uniformDensity (p-b₀) (p+b₀)) := by
    rw [pair_uniform_test_tail ξ p b₀ c hb₀,additive_uniform_size p hb₀ hα hα₁]
    exact size
  have h₀ : p-b₀ < p+b₀ := by linarith
  have h₁ : A-b₁ < A+b₁ := by linarith
  rw [← pair_uniform_test_tail ξ A b₁ c hb₁]
  have he : (((p+b₀)-(p-b₀))/((A+b₁)-(A-b₁))) * ((p+b₀)-(p-b₀))⁻¹ =
      ((A+b₁)-(A-b₁))⁻¹ := by
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (sub_ne_zero.mpr h₀.ne'),one_mul]
  by_cases hc : A-b₁ ≤ c
  · have hk : 0 ≤ ((p+b₀)-(p-b₀))/((A+b₁)-(A-b₁)) := by positivity
    apply independent_record_envelope ξ (density_measurable ..) (density_measurable ..)
      (density_integrable ..) (density_integrable ..)
      (uniform_density_nonneg h₀.le) (uniform_density_nonneg h₁.le) hk
      (fun x => ⟨?_,?_⟩) test ht htb hsize
    · intro hx
      by_cases h : x ∈ Icc (A-b₁) (A+b₁)
      · have h' : x ∈ Icc (p-b₀) (p+b₀) := ⟨hl.trans h.1,hx.trans hh⟩
        simp only [uniformDensity,if_pos h,if_pos h']
        exact he.symm.le
      · simp only [uniformDensity,if_neg h]
        exact mul_nonneg hk (uniform_density_nonneg h₀.le x)
    · intro hx
      by_cases h : x ∈ Icc (p-b₀) (p+b₀)
      · have h' : x ∈ Icc (A-b₁) (A+b₁) := ⟨hc.trans hx.le,h.2.trans hu⟩
        simp only [uniformDensity,if_pos h,if_pos h']
        exact he.le
      · simp only [uniformDensity,if_neg h,mul_zero]
        exact uniform_density_nonneg h₁.le x
  · apply independent_record_envelope ξ (density_measurable ..) (density_measurable ..)
      (density_integrable ..) (density_integrable ..)
      (uniform_density_nonneg h₀.le) (uniform_density_nonneg h₁.le) (k := 0) le_rfl
      (fun x => ⟨?_,?_⟩) test ht htb hsize
    · intro hx
      have h : x ∉ Icc (A-b₁) (A+b₁) := fun h => hc (h.1.trans hx)
      simp [uniformDensity,h]
    · intro _
      simpa only [zero_mul] using uniform_density_nonneg h₁.le x

private theorem gaussian_affine_measure (p : ℝ) (b : ℝ≥0) :
    normalLaw.map (fun x => p + b*x) = gaussianReal p (b*b) := by
  unfold normalLaw
  change Measure.map ((fun x : ℝ => p+x) ∘ (fun x : ℝ => (b : ℝ)*x)) _ = _
  rw [← Measure.map_map (by fun_prop : Measurable (fun x : ℝ => p+x))
    (by fun_prop : Measurable (fun x : ℝ => (b : ℝ)*x)),
    gaussianReal_map_const_mul,gaussianReal_map_const_add]
  simp only [mul_zero,mul_one,zero_add,pow_two]
  rfl

theorem pair_gaussian_test_tail {X : Type*} [MeasurableSpace X]
    (ξ : Measure X) [IsProbabilityMeasure ξ] (p : ℝ) (b : ℝ≥0) (c : ℝ) (hb : b ≠ 0) :
    (∫ z, upperTest c z.2 ∂independentRecord ξ (gaussianPDFReal p (b*b))) =
      ((normalLaw.map (fun x => p + b*x)) (Ioi c)).toReal := by
  have hb' : b*b ≠ 0 := mul_ne_zero hb hb
  rw [independentRecord_eq_prod ξ (measurable_gaussianPDFReal ..), gaussian_affine_measure]
  rw [← gaussianPDF_def,← gaussianReal_of_var_ne_zero p hb']
  have hh := integral_prod_mul (μ := ξ) (ν := gaussianReal p (b*b))
    (fun _ : X => (1 : ℝ)) (upperTest c)
  simp only [one_mul,integral_const,probReal_univ,one_smul] at hh
  rw [hh]
  change ∫ x, upperTest c x ∂gaussianReal p (b*b) = _
  have he : upperTest c = (Ioi c).indicator (fun _ : ℝ => (1 : ℝ)) := rfl
  rw [he,integral_indicator_const _ measurableSet_Ioi,measureReal_def,smul_eq_mul,mul_one]

theorem pair_gaussian_optimal {X : Type*} [MeasurableSpace X]
    (ξ : Measure X) [IsProbabilityMeasure ξ] {p A z α : ℝ} (b : ℝ≥0) (hb : 0 < b)
    (hp : p ≤ A) (hz : cdf normalLaw z = 1-α)
    (test : X × ℝ → ℝ) (ht : Measurable test) (htb : ∀ x, test x ∈ Icc (0:ℝ) 1)
    (size : (∫ x, test x ∂independentRecord ξ (gaussianPDFReal p (b*b))) ≤ α) :
    (∫ x, test x ∂independentRecord ξ (gaussianPDFReal A (b*b))) ≤
      cdf normalLaw ((A-p)/(b : ℝ)-z) := by
  let c := p+(b : ℝ)*z
  let v : ℝ≥0 := b*b
  let k := Real.exp (gaussianSlope p A v c)
  have he (P : ℝ) :
      (∫ x, upperTest c x.2 ∂independentRecord ξ (gaussianPDFReal P v)) =
        cdf normalLaw ((P-p)/(b : ℝ)-z) := by
    rw [pair_gaussian_test_tail ξ P b c hb.ne']
    exact gaussian_power_at_cutoff p P z (by exact_mod_cast hb)
  have hsize : (∫ x, test x ∂independentRecord ξ (gaussianPDFReal p v)) ≤
      ∫ x, upperTest c x.2 ∂independentRecord ξ (gaussianPDFReal p v) := by
    rw [he,sub_self,zero_div,zero_sub,standard_cdf_reflect,hz]
    linarith
  rw [← he A]
  have hv : 0 < v := mul_pos hb hb
  apply independent_record_envelope ξ (measurable_gaussianPDFReal ..)
    (measurable_gaussianPDFReal ..) (integrable_gaussianPDFReal ..)
    (integrable_gaussianPDFReal ..) (gaussianPDFReal_nonneg _ _)
    (gaussianPDFReal_nonneg _ _) (show 0 ≤ k from (Real.exp_pos _).le) ?_ test ht htb hsize
  intro x
  have hmono := gaussianSlope_monotone hp (show 0 < (v : ℝ) by exact_mod_cast hv)
  rw [gaussian_likelihood_factor p A v x]
  exact ⟨fun h => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hmono h))
      (gaussianPDFReal_nonneg ..),
    fun h => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hmono h.le))
      (gaussianPDFReal_nonneg ..)⟩

#print axioms pair_uniform_optimal
#print axioms pair_gaussian_optimal

end
end Calipse
