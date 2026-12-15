import CalipseExperiment
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Probability.Independence.Basic

/-! Bridges from protocol assumptions to the hypotheses in the power and risk proofs. -/
namespace Calipse

open MeasureTheory Set ProbabilityTheory
noncomputable section

theorem relative_observation_coverage {Ω ι : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (μ : ι → ℝ) (noise : Ω → ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hμ : ∀ i, 0 ≤ μ i) (hnoise : ∀ᵐ ω ∂m, ∀ i, |noise ω i| ≤ 1) :
    ∀ᵐ ω ∂m, RelativeBox μ (observe μ (noise ω) δ) δ :=
  hnoise.mono (fun _ hw => observe_mem hμ hδ hw)

theorem nonnegative_zero_peak {ι : Type*} [Fintype ι] [Nonempty ι] {y : ι → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hp : peak y = 0) : y = 0 := by
  ext i
  have hi := le_peak y i
  rw [hp] at hi
  exact le_antisymm hi (hy i)

/-- Equality of the joint noise/calibration law suffices. Dependence is
permitted if that joint law is shared. Equality of marginals alone is weaker. -/
theorem proportional_shared_joint_law {Ω₀ Ω₁ ι : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [Fintype ι] [Nonempty ι]
    (m₀ : Measure Ω₀) (m₁ : Measure Ω₁) (μ : ι → ℝ) (δ : ℝ) {a : ℝ} (ha : 0 < a)
    (input₀ : Ω₀ → (ι → ℝ) × ℝ) (input₁ : Ω₁ → (ι → ℝ) × ℝ)
    (h₀ : Measurable input₀) (h₁ : Measurable input₁)
    (hJoint : Measure.map input₀ m₀ = Measure.map input₁ m₁) :
    Measure.map (fun ω => (ratios (observe (fun i => a * μ i) (input₀ ω).1 δ),
        (input₀ ω).2)) m₀ =
      Measure.map (fun ω => (ratios (observe μ (input₁ ω).1 δ), (input₁ ω).2)) m₁ := by
  let record (z : (ι → ℝ) × ℝ) := (ratios (observe μ z.1 δ), z.2)
  have readMeas (i : ι) : Measurable (fun z : (ι → ℝ) × ℝ => observe μ z.1 δ i) := by
    unfold observe
    fun_prop
  have peakMeas : Measurable (fun z : (ι → ℝ) × ℝ => peak (observe μ z.1 δ)) := by
    let reading (i : ι) (z : (ι → ℝ) × ℝ) := observe μ z.1 δ i
    have hMeas := Finset.measurable_sup' Finset.univ_nonempty
      (f := reading) (fun i _ => readMeas i)
    convert hMeas using 1
    funext z
    exact (Finset.sup'_apply Finset.univ_nonempty reading z).symm
  have hRecord : Measurable record :=
    (measurable_pi_lambda _ (fun i => (readMeas i).div peakMeas)).prodMk measurable_snd
  have hEq : (fun ω => (ratios (observe (fun i => a * μ i) (input₀ ω).1 δ),
        (input₀ ω).2)) = record ∘ input₀ := by
    funext ω
    exact proportional_records μ (input₀ ω).1 δ ha (input₀ ω).2
  rw [hEq, ← Measure.map_map hRecord h₀, hJoint, Measure.map_map hRecord h₁]
  rfl

theorem shared_joint_of_independent_marginals {Ω₀ Ω₁ X Y : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [MeasurableSpace X] [MeasurableSpace Y]
    (m₀ : Measure Ω₀) (m₁ : Measure Ω₁) [IsFiniteMeasure m₀] [IsFiniteMeasure m₁]
    (u₀ : Ω₀ → X) (c₀ : Ω₀ → Y) (u₁ : Ω₁ → X) (c₁ : Ω₁ → Y)
    (hu₀ : Measurable u₀) (hc₀ : Measurable c₀)
    (hu₁ : Measurable u₁) (hc₁ : Measurable c₁)
    (ind₀ : IndepFun u₀ c₀ m₀) (ind₁ : IndepFun u₁ c₁ m₁)
    (hu : m₀.map u₀ = m₁.map u₁) (hc : m₀.map c₀ = m₁.map c₁) :
    m₀.map (fun ω => (u₀ ω, c₀ ω)) = m₁.map (fun ω => (u₁ ω, c₁ ω)) := by
  rw [ind₀.map_prod_eq_prod_map_map hu₀.aemeasurable hc₀.aemeasurable,
    ind₁.map_prod_eq_prod_map_map hu₁.aemeasurable hc₁.aemeasurable, hu, hc]

/-- The inferred cutoff is increasing in P for the fixed-width laws and
for the relative uniform law with a positive lower endpoint. -/
theorem calibration_cutoffs_monotone {b α shift : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hα : α ≤ 1) :
    StrictMono (fun P : ℝ => P + shift) ∧
    StrictMono (fun P : ℝ => P * (1 + b * (1 - 2*α))) := by
  have hs : 0 < 1 + b * (1 - 2*α) := by
    have h := mul_le_mul_of_nonneg_left (show -1 ≤ 1 - 2*α by linarith) hb₀
    linarith
  exact ⟨fun _ _ h => add_lt_add_left h shift, fun _ _ h => mul_lt_mul_of_pos_right h hs⟩

/-- Validity for every measurable trace event. On positive-probability
events this is the conditional size bound. -/
theorem independent_trace_event_risk {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] (m : Measure Ω) (trace : Ω → X)
    (calibration : Ω → ℝ) (hind : IndepFun trace calibration m)
    (cutoff : ℝ) (reject : Set Ω)
    (hinclusion : ∀ᵐ ω ∂m, ω ∈ reject → cutoff < calibration ω)
    (α : ENNReal) (htail : m {ω | cutoff < calibration ω} ≤ α)
    (event : Set X) (hevent : MeasurableSet event) :
    m (reject ∩ trace ⁻¹' event) ≤ α * m (trace ⁻¹' event) := by
  have hsub : m (reject ∩ trace ⁻¹' event) ≤
      m (trace ⁻¹' event ∩ calibration ⁻¹' Ioi cutoff) := by
    apply measure_mono_ae
    filter_upwards [hinclusion] with ω hw hω
    exact ⟨hω.2, hw hω.1⟩
  have hmul := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
    event (Ioi cutoff) hevent measurableSet_Ioi
  calc
    _ ≤ _ := hsub
    _ = m (trace ⁻¹' event) * m (calibration ⁻¹' Ioi cutoff) := hmul
    _ ≤ m (trace ⁻¹' event) * α := mul_le_mul_right htail _
    _ = α * m (trace ⁻¹' event) := mul_comm _ _

/-- If coverage is only probabilistic, its failure probability enters the
marginal risk in addition to the calibration tail probability. -/
theorem risk_with_coverage_failure {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (coverage reject tail : Set Ω) (α ε : ENNReal)
    (hcoverage : m coverageᶜ ≤ ε) (htail : m tail ≤ α)
    (hsub : reject ∩ coverage ⊆ tail) : m reject ≤ α + ε := by
  have h : reject ⊆ tail ∪ coverageᶜ := by
    intro ω hw
    by_cases hc : ω ∈ coverage
    · exact Or.inl (hsub ⟨hw, hc⟩)
    · exact Or.inr hc
  exact (measure_mono h).trans ((measure_union_le _ _).trans (add_le_add htail hcoverage))

end
end Calipse
