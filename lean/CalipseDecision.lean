import CalipseReadings
import CalipseExperiment

/-! A measurable fixed-design witness for the four-reading lower power
envelope. A trace in the predeclared target window is compatible only
with null means in the certified expanded box. -/
namespace Calipse

open MeasureTheory Set
noncomputable section

def fixedWindowRejects (f : Fin 4 → ℝ) (δ cutoff : ℝ) (z : (Fin 4 → ℝ) × ℝ) : Prop :=
  RelativeBox f z.1 δ ∧ cutoff < z.2

theorem fixed_window_borel (f : Fin 4 → ℝ) (δ cutoff : ℝ) :
    MeasurableSet {z | fixedWindowRejects f δ cutoff z} := by
  have hh (i : Fin 4) :
      MeasurableSet {z : (Fin 4 → ℝ) × ℝ | |z.1 i-f i| ≤ δ*f i} := by
    have hc : Continuous (fun z : (Fin 4 → ℝ) × ℝ => z.1 i-f i) :=
      ((continuous_apply i).comp continuous_fst).sub continuous_const
    exact measurableSet_le (continuous_abs.measurable.comp hc.measurable) measurable_const
  have he : {z | fixedWindowRejects f δ cutoff z} =
      (⋂ i : Fin 4, {z : (Fin 4 → ℝ) × ℝ | |z.1 i-f i| ≤ δ*f i}) ∩
        {z : (Fin 4 → ℝ) × ℝ | cutoff < z.2} := by
    ext z
    simp [fixedWindowRejects,RelativeBox]
  rw [he]
  exact (MeasurableSet.iInter hh).inter (measurableSet_lt measurable_const measurable_snd)

/-- A certified expanded box yields a tail lower bound under the analytic
target and never uses an unobserved peak in the test. -/
theorem fixed_window_power {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (f : Fin 4 → ℝ) (δ cutoff : ℝ) (trace : Ω → Fin 4 → ℝ)
    (calibration : Ω → ℝ) (h : ∀ᵐ ω ∂m, RelativeBox f (trace ω) δ) :
    m {ω | fixedWindowRejects f δ cutoff (trace ω,calibration ω)} =
      m {ω | cutoff < calibration ω} := by
  apply measure_congr
  filter_upwards [h] with ω hw
  apply propext
  change (RelativeBox f (trace ω) δ ∧ cutoff < calibration ω) ↔ cutoff < calibration ω
  simp [hw]

/-- Every mean obeying the certified cap gives the stated size, even
with dependence between the trace and the calibration coordinates. -/
theorem fixed_window_compound_risk {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (k : Fin 3) (a x : Fin 2 → ℝ)
    (trace : Ω → Fin 4 → ℝ) (calibration : Ω → ℝ)
    (coverage : ∀ᵐ ω ∂m, RelativeBox (fun i : Fin 4 => uniformStep a x (i.val+1))
      (trace ω) (1/10000)) (cutoff : ℝ → ℝ) (hmono : Monotone cutoff)
    (α : ENNReal) (size : m {ω | cutoff (∑ i,a i) < calibration ω} ≤ α) :
    m {ω | fixedWindowRejects (familyReads k) (1/10000) (cutoff (noisyFamilyCap k))
        (trace ω,calibration ω)} ≤ α := by
  refine (measure_mono_ae ?_).trans size
  filter_upwards [coverage] with ω hω hrej
  obtain ⟨hit,htail⟩ := hrej
  have hh := expanded_target_box (by norm_num : (0 : ℝ) ≤ 1/10000)
    (by norm_num : (1/10000 : ℝ) < 1) hit hω
  have hbox (i : Fin 4) :
      uniformStep a x (i.val+1) ∈
        Icc (familyReads k i*(9999/10001)) (familyReads k i*(10001/9999)) := by
    have h := hh i
    change _ ≤ _ ∧ _ ≤ _
    norm_num at h ⊢
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  exact (hmono (family_noisy_compatible_plateau k a x hbox)).trans_lt htail

#print axioms fixed_window_borel
#print axioms fixed_window_power
#print axioms fixed_window_compound_risk

end
end Calipse
