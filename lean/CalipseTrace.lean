import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite observation model, with the maximum taken after perturbation. -/

namespace Calipse

noncomputable section

def peak {ι : Type*} [Fintype ι] [Nonempty ι] (y : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty y

def ratios {ι : Type*} [Fintype ι] [Nonempty ι] (y : ι → ℝ) : ι → ℝ :=
  fun i => y i / peak y

theorem le_peak {ι : Type*} [Fintype ι] [Nonempty ι] (y : ι → ℝ) (i : ι) :
    y i ≤ peak y := Finset.le_sup' y (Finset.mem_univ i)

theorem peak_le {ι : Type*} [Fintype ι] [Nonempty ι] {y : ι → ℝ} {M : ℝ}
    (h : ∀ i, y i ≤ M) : peak y ≤ M :=
  (Finset.sup'_le_iff _ _).mpr (fun i _ => h i)

theorem peak_attained {ι : Type*} [Fintype ι] [Nonempty ι] (y : ι → ℝ) :
    ∃ i, peak y = y i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty y
  exact ⟨i, hi⟩

theorem peak_mul {ι : Type*} [Fintype ι] [Nonempty ι] (y : ι → ℝ) {a : ℝ}
    (ha : 0 ≤ a) : peak (fun i => a * y i) = a * peak y := by
  apply le_antisymm
  · exact peak_le (fun i => mul_le_mul_of_nonneg_left (le_peak y i) ha)
  · obtain ⟨i, hi⟩ := peak_attained y
    rw [hi]
    exact le_peak (fun i => a * y i) i

theorem ratios_mul {ι : Type*} [Fintype ι] [Nonempty ι] (y : ι → ℝ) {a : ℝ}
    (ha : 0 < a) : ratios (fun i => a * y i) = ratios y := by
  funext i
  simp only [ratios, peak_mul y ha.le, mul_div_mul_left _ _ ha.ne']

theorem recover_trace {ι : Type*} [Fintype ι] [Nonempty ι] {y : ι → ℝ}
    (h : peak y ≠ 0) : (fun i => ratios y i * peak y) = y := by
  funext i
  exact div_mul_cancel₀ _ h

def observe {ι : Type*} (μ noise : ι → ℝ) (δ : ℝ) : ι → ℝ :=
  fun i => μ i * (1 + δ * noise i)

def RelativeBox {ι : Type*} (μ y : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ i, |y i - μ i| ≤ δ * μ i

theorem observe_mem {ι : Type*} {μ noise : ι → ℝ} {δ : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hδ : 0 ≤ δ) (hnoise : ∀ i, |noise i| ≤ 1) :
    RelativeBox μ (observe μ noise δ) δ := by
  intro i
  have he : observe μ noise δ i - μ i = (δ * μ i) * noise i := by
    unfold observe
    ring
  rw [he, abs_mul, abs_of_nonneg (mul_nonneg hδ (hμ i))]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (hnoise i) (mul_nonneg hδ (hμ i))

theorem relativeBox_iff {ι : Type*} {μ y : ι → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    RelativeBox μ y δ ↔ ∀ i, y i / (1 + δ) ≤ μ i ∧ μ i ≤ y i / (1 - δ) := by
  have hp : 0 < 1 + δ := by linarith
  simp only [RelativeBox, abs_le, div_le_iff₀ hp, le_div_iff₀ (sub_pos.mpr hδ')]
  constructor
  · intro h i
    obtain ⟨hl, hu⟩ := h i
    exact ⟨by linarith, by linarith⟩
  · intro h i
    obtain ⟨hl, hu⟩ := h i
    exact ⟨by linarith, by linarith⟩

theorem expanded_target_box {ι : Type*} {f q y : ι → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ < 1) (hf : RelativeBox f y δ) (hq : RelativeBox q y δ) :
    ∀ i, f i / ((1 + δ) / (1 - δ)) ≤ q i ∧ q i ≤ ((1 + δ) / (1 - δ)) * f i := by
  intro i
  have hp : 0 < 1 + δ := by linarith
  have hm : 0 < 1 - δ := sub_pos.mpr hδ'
  obtain ⟨hfl, hfu⟩ := (relativeBox_iff hδ hδ').mp hf i
  obtain ⟨hql, hqu⟩ := (relativeBox_iff hδ hδ').mp hq i
  constructor
  · rw [div_div_eq_mul_div, div_le_iff₀ hp]
    exact (le_div_iff₀ hm).mp hfu |>.trans ((div_le_iff₀ hp).mp hql)
  · rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    calc
      q i * (1 - δ) ≤ y i := (le_div_iff₀ hm).mp hqu
      _ ≤ f i * (1 + δ) := (div_le_iff₀ hp).mp hfl
      _ = (1 + δ) * f i := mul_comm _ _

theorem peak_error {ι : Type*} [Fintype ι] [Nonempty ι] {μ y : ι → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hbox : RelativeBox μ y δ) :
    |peak y - peak μ| ≤ δ * peak μ := by
  have h : ∀ i, |y i - μ i| ≤ δ * peak μ := fun i =>
    (hbox i).trans (mul_le_mul_of_nonneg_left (le_peak μ i) hδ)
  apply abs_le.mpr
  constructor
  · obtain ⟨i, hi⟩ := peak_attained μ
    have hl := (abs_le.mp (h i)).1
    have hy := le_peak y i
    linarith
  · obtain ⟨i, hi⟩ := peak_attained y
    have hu := (abs_le.mp (h i)).2
    have hμ := le_peak μ i
    linarith

/-- A simultaneous error bound even when the observed maximizing index changes. -/
theorem normalization_error {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ y : ι → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hμ : ∀ i, 0 ≤ μ i) (hM : 0 < peak μ) (hbox : RelativeBox μ y δ) :
    ∀ i, |ratios y i - ratios μ i| ≤ 2 * δ / (1 - δ) := by
  let M := peak μ
  let N := peak y
  have he : |N - M| ≤ δ * M := peak_error hδ hbox
  have hscale : (1 - δ) * M ≤ N := by linarith [(abs_le.mp he).1]
  have hN : 0 < N := (mul_pos (sub_pos.mpr hδ') hM).trans_le hscale
  intro i
  have hi : |y i - μ i| ≤ δ * M :=
    (hbox i).trans (mul_le_mul_of_nonneg_left (le_peak μ i) hδ)
  have hr0 : 0 ≤ μ i / M := div_nonneg (hμ i) hM.le
  have hr1 : μ i / M ≤ 1 := (div_le_one hM).mpr (le_peak μ i)
  have he' : |M - N| ≤ δ * M := by rw [abs_sub_comm]; exact he
  have hproduct : |μ i / M * (M - N)| ≤ δ * M := by
    rw [abs_mul, abs_of_nonneg hr0]
    exact (mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)).trans (by simpa using he')
  have hex : ratios y i - ratios μ i = ((y i - μ i) + μ i / M * (M - N)) / N := by
    change y i / N - μ i / M = _
    field_simp [hN.ne', show M ≠ 0 from hM.ne']
    ring
  rw [hex, abs_div, abs_of_nonneg hN.le]
  calc
    _ ≤ (2 * δ * M) / N := (div_le_div_iff_of_pos_right hN).mpr
      ((abs_add_le ..).trans (by linarith))
    _ ≤ (2 * δ * M) / ((1 - δ) * M) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos (sub_pos.mpr hδ') hM) hscale
    _ = _ := by
      exact mul_div_mul_right _ _ hM.ne'

/-- The same multiplicative noise and the same calibration realization give
identical ratio records under a proportional, same-plateau rival. -/
theorem proportional_records {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ noise : ι → ℝ) (δ : ℝ) {a : ℝ} (ha : a > 0) (c : ℝ) :
    (ratios (observe (fun i => a * μ i) noise δ), c) =
      (ratios (observe μ noise δ), c) := by
  have h : observe (fun i => a * μ i) noise δ =
      fun i => a * observe μ noise δ i := by
    funext i
    simp only [observe, mul_assoc]
  rw [h, ratios_mul _ ha]

#print axioms recover_trace
#print axioms expanded_target_box
#print axioms normalization_error
#print axioms proportional_records

end
end Calipse
