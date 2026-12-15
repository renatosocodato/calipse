import CalipseLaws
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Calipse

open MeasureTheory Set

noncomputable section

/-- Dominating measure for an independent experiment with trace law ξ and
calibration density d with respect to the real Lebesgue measure. -/
def independentRecord {X : Type*} [MeasurableSpace X] (ξ : Measure X) (d : ℝ → ℝ) :
    Measure (X × ℝ) :=
  (ξ.prod volume).withDensity (fun z => ENNReal.ofReal (d z.2))

theorem independent_test_integral {X : Type*} [MeasurableSpace X]
    (ξ : Measure X) (d : ℝ → ℝ) (hd : Measurable d) (hpos : ∀ x, 0 ≤ d x)
    (test : X × ℝ → ℝ) :
    (∫ z, test z ∂independentRecord ξ d) =
      ∫ z, test z * d z.2 ∂ξ.prod volume := by
  have hfinite : ∀ᵐ z ∂ξ.prod (volume : Measure ℝ), ENNReal.ofReal (d z.2) < ⊤ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  rw [independentRecord, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop : Measurable (fun z : X × ℝ => ENNReal.ofReal (d z.2))) hfinite]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by simp [ENNReal.toReal_ofReal (hpos _), smul_eq_mul, mul_comm])

/-- An independent shared trace law cannot improve the most powerful
calibration-only decision. The competitor can use the entire record. -/
theorem independent_record_envelope {X : Type*} [MeasurableSpace X]
    (ξ : Measure X) [IsFiniteMeasure ξ] {d₀ d₁ : ℝ → ℝ}
    (hm₀ : Measurable d₀) (hm₁ : Measurable d₁)
    (h₀ : Integrable d₀) (h₁ : Integrable d₁)
    (hn₀ : ∀ x, 0 ≤ d₀ x) (hn₁ : ∀ x, 0 ≤ d₁ x)
    {c k : ℝ} (hk : 0 ≤ k)
    (hs : ∀ x, (x ≤ c → d₁ x ≤ k*d₀ x) ∧ (c < x → k*d₀ x ≤ d₁ x))
    (test : X × ℝ → ℝ) (ht : Measurable test) (htb : ∀ z, test z ∈ Icc (0:ℝ) 1)
    (hsz : (∫ z, test z ∂independentRecord ξ d₀) ≤
      ∫ z, upperTest c z.2 ∂independentRecord ξ d₀) :
    (∫ z, test z ∂independentRecord ξ d₁) ≤
      ∫ z, upperTest c z.2 ∂independentRecord ξ d₁ := by
  simp only [independent_test_integral ξ _ hm₀ hn₀] at hsz
  simp only [independent_test_integral ξ _ hm₁ hn₁]
  apply most_powerful_of_density_sign hk (h₀.comp_snd ξ) (h₁.comp_snd ξ) ?_ ht ?_ htb ?_ hsz
  · have hs : MeasurableSet {z : X × ℝ | c < z.2} := measurableSet_lt measurable_const measurable_snd
    exact Measurable.ite hs measurable_const measurable_const
  · intro z
    unfold upperTest
    split <;> simp
  · intro z
    exact upperTest_sign (htb z) (hs z.2).1 (hs z.2).2

theorem randomized_baseline {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (α : ℝ) : (∫ _ : X, α ∂μ) = α := by simp

#print axioms independent_test_integral
#print axioms independent_record_envelope
#print axioms randomized_baseline

end
end Calipse
