import CalipseReadings
import CalipseExperiment

/-! A measurable fixed-design witness for the four-reading lower power
envelope. A trace in the predeclared target window is compatible only
with null means in the certified expanded box. -/
namespace Calipse

open MeasureTheory Set
noncomputable section

def fixedWindowRejects {ι : Type*} (f : ι → ℝ) (δ cutoff : ℝ) (z : (ι → ℝ) × ℝ) : Prop :=
  RelativeBox f z.1 δ ∧ cutoff < z.2

theorem fixed_window_borel {ι : Type*} [Fintype ι] (f : ι → ℝ) (δ cutoff : ℝ) :
    MeasurableSet {z | fixedWindowRejects f δ cutoff z} := by
  have hh (i : ι) :
      MeasurableSet {z : (ι → ℝ) × ℝ | |z.1 i-f i| ≤ δ*f i} := by
    have hc : Continuous (fun z : (ι → ℝ) × ℝ => z.1 i-f i) :=
      ((continuous_apply i).comp continuous_fst).sub continuous_const
    exact measurableSet_le (continuous_abs.measurable.comp hc.measurable) measurable_const
  have he : {z | fixedWindowRejects f δ cutoff z} =
      (⋂ i : ι, {z : (ι → ℝ) × ℝ | |z.1 i-f i| ≤ δ*f i}) ∩
        {z : (ι → ℝ) × ℝ | cutoff < z.2} := by
    ext z
    simp [fixedWindowRejects,RelativeBox]
  rw [he]
  exact (MeasurableSet.iInter hh).inter (measurableSet_lt measurable_const measurable_snd)

/-- A certified expanded box yields a tail lower bound under the analytic
target and never uses an unobserved peak in the test. -/
theorem fixed_window_power {Ω ι : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (f : ι → ℝ) (δ cutoff : ℝ) (trace : Ω → ι → ℝ)
    (calibration : Ω → ℝ) (h : ∀ᵐ ω ∂m, RelativeBox f (trace ω) δ) :
    m {ω | fixedWindowRejects f δ cutoff (trace ω,calibration ω)} =
      m {ω | cutoff < calibration ω} := by
  apply measure_congr
  filter_upwards [h] with ω hw
  apply propext
  change (RelativeBox f (trace ω) δ ∧ cutoff < calibration ω) ↔ cutoff < calibration ω
  simp [hw]

/-- The window rule controls each member of a composite null whenever all
means that could enter its window satisfy the prespecified plateau cap. -/
theorem fixed_window_risk_of_expanded_cap {Ω ι : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (f μ : ι → ℝ) (P bound δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (trace : Ω → ι → ℝ) (calibration : Ω → ℝ)
    (coverage : ∀ᵐ ω ∂m, RelativeBox μ (trace ω) δ)
    (cap : (∀ i, f i / ((1+δ)/(1-δ)) ≤ μ i ∧ μ i ≤ ((1+δ)/(1-δ))*f i) → P ≤ bound)
    (cutoff : ℝ → ℝ) (mono : Monotone cutoff) (α : ENNReal)
    (size : m {ω | cutoff P < calibration ω} ≤ α) :
    m {ω | fixedWindowRejects f δ (cutoff bound) (trace ω,calibration ω)} ≤ α := by
  refine (measure_mono_ae ?_).trans size
  filter_upwards [coverage] with ω hw hrej
  exact (mono (cap (expanded_target_box hδ hδ' hrej.1 hw))).trans_lt hrej.2

/-- The window-overlap penalty offsets growth of the null calibration tail.
Here b is the inverse expansion ratio, and G bounds the increase at the
edge of the expanded box. -/
theorem uniform_window_overlap_controls_size {α b G t : ℝ}
    (hα : 0 ≤ α) (hb : 0 < b) (ht : 0 ≤ t) (ht' : t ≤ 1) (hg : G ≤ α*b) :
    ((1-t)/(1-(1-b)*t))*(α+G*t) ≤ α := by
  have ht0 : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have hb' : 0 < 1-(1-b)*t := by
    rcases eq_or_lt_of_le ht' with h | h
    · simpa [h] using hb
    · nlinarith [mul_nonneg hb.le ht]
  have h₁ := mul_le_mul_of_nonneg_right hg ht
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add_left h₁ α) ht0
  have h₃ : 0 ≤ (α*b*t)*t := mul_nonneg (mul_nonneg (mul_nonneg hα hb.le) ht) ht
  rw [div_mul_eq_mul_div, div_le_iff₀ hb']
  nlinarith only [h₂, h₃]

/-- At zero trace error only a null with exactly the target means can
enter the window. Its plateau bound is the one needed for exact attainment. -/
theorem exact_trace_window_risk {Ω ι : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (f μ : ι → ℝ) (P bound : ℝ) (trace : Ω → ι → ℝ)
    (calibration : Ω → ℝ) (coverage : ∀ᵐ ω ∂m, trace ω = μ)
    (cap : μ = f → P ≤ bound)
    (cutoff : ℝ → ℝ) (mono : Monotone cutoff) (α : ENNReal)
    (size : m {ω | cutoff P < calibration ω} ≤ α) :
    m {ω | fixedWindowRejects f 0 (cutoff bound) (trace ω,calibration ω)} ≤ α := by
  refine fixed_window_risk_of_expanded_cap m f μ P bound 0 le_rfl (by norm_num)
    trace calibration ?_ ?_ cutoff mono α size
  · filter_upwards [coverage] with ω h
    intro i
    simp [h]
  · intro h
    apply cap
    funext i
    have hi := h i
    simp only [add_zero, sub_zero, div_one, one_mul] at hi
    exact le_antisymm hi.2 hi.1

/-- A certificate at a given noise width covers every smaller width
when the means are nonnegative. -/
theorem relative_box_mono {ι : Type*} {μ y : ι → ℝ} {δ δ' : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hwidth : δ ≤ δ') (h : RelativeBox μ y δ) :
    RelativeBox μ y δ' :=
  fun i => (h i).trans (mul_le_mul_of_nonneg_right hwidth (hμ i))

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
