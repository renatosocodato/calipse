import CalipseTrace
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Statistical assertions for measurable experiments. Here noise laws are
scientific assumptions and no approximation of a probability is used. -/
namespace Calipse

open MeasureTheory Set

section Measure

variable {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)

theorem proportional_pushforward {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ : ι → ℝ) (noise : Ω → ι → ℝ) (δ : ℝ) {a : ℝ} (ha : a > 0) (c : Ω → ℝ) :
    Measure.map (fun ω => (ratios (observe (fun i => a * μ i) (noise ω) δ), c ω)) m =
      Measure.map (fun ω => (ratios (observe μ (noise ω) δ), c ω)) m := by
  congr 1
  funext ω
  exact proportional_records μ (noise ω) δ ha (c ω)

/-- A rival with the same record gives the bound for every decision on that
record, including one represented by a shared randomization coordinate. -/
theorem equal_record_risk_ceiling {X : Type*} [MeasurableSpace X]
    {target rival : Measure X} (h : target = rival)
    (reject : Set X) (α : ENNReal) (size : rival reject ≤ α) : target reject ≤ α := by
  simpa only [h] using size

/-- On the trace-coverage event the operational rejection event is contained
in the calibration tail at the true plateau. This proves marginal validity
even before invoking the stronger conditional independence argument. -/
theorem calibrated_exclusion_risk (P : ℝ) (compatible : Ω → Set ℝ)
    (certifiedCap : Ω → Option ℝ) (quantile : ℝ → ℝ) (calibration : Ω → ℝ)
    (hcoverage : ∀ᵐ ω ∂m, P ∈ compatible ω)
    (hcap : ∀ ω S, certifiedCap ω = some S → ∀ p ∈ compatible ω, p ≤ S)
    (hmono : Monotone quantile)
    (α : ENNReal) (htail : m {ω | quantile P < calibration ω} ≤ α) :
    m {ω | ¬ (compatible ω).Nonempty ∨
      ∃ S, certifiedCap ω = some S ∧ quantile S < calibration ω} ≤ α := by
  refine (measure_mono_ae ?_).trans htail
  filter_upwards [hcoverage] with ω hω hreject
  rcases hreject with hempty | ⟨S, hS, hval⟩
  · exact (hempty ⟨P, hω⟩).elim
  · exact (hmono (hcap ω S hS P hω)).trans_lt hval

/-- The target-box cap gives a lower power bound when the actual observable
cap is at most that value on every nonempty target compatibility set. -/
theorem calibrated_exclusion_power (targetCap : ℝ) (compatible : Ω → Set ℝ)
    (certifiedCap : Ω → Option ℝ) (quantile : ℝ → ℝ) (calibration : Ω → ℝ)
    (hcap : ∀ᵐ ω ∂m, (compatible ω).Nonempty →
      ∃ S, certifiedCap ω = some S ∧ S ≤ targetCap)
    (hmono : Monotone quantile) :
    m {ω | quantile targetCap < calibration ω} ≤
      m {ω | ¬ (compatible ω).Nonempty ∨
        ∃ S, certifiedCap ω = some S ∧ quantile S < calibration ω} := by
  exact measure_mono_ae (by
    filter_upwards [hcap] with ω hω htail
    change quantile targetCap < calibration ω at htail
    by_cases h : (compatible ω).Nonempty
    · obtain ⟨S, hS, hbound⟩ := hω h
      exact Or.inr ⟨S, hS, (hmono hbound).trans_lt htail⟩
    · exact Or.inl h)

end Measure

#print axioms proportional_pushforward
#print axioms equal_record_risk_ceiling
#print axioms calibrated_exclusion_risk
#print axioms calibrated_exclusion_power

end Calipse
