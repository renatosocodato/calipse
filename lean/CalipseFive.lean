import CalipseTrace
import CalipseScaledInputs
import Mathlib.Topology.Order.Lattice
import CalipseMatrix
import CaputoVerified
import UniformSharp

/-! The reference five-reading certificate, composed from the analytic
Caputo interval proof, the exact uniform-grid boundary, and trace error. -/

namespace Calipse

open CaputoRational CaputoUniformLink BoundaryRealization

noncomputable section

def caputoTarget4 : Fin (2*2) → ℝ :=
  freeReadings CaputoVerified.moments

theorem caputo_target_posDef :
    (hankel 3 (SharpBoundary.moments caputoTarget4 0)).PosDef ∧
    (localizing 2 (SharpBoundary.moments caputoTarget4 0)).PosDef := by
  let d := normalizedIncrements CaputoVerified.moments
  have hd : firstFive (SharpBoundary.moments caputoTarget4 0) = d := by
    simpa [caputoTarget4, d, cornerIncrements] using
      five_moments CaputoVerified.moments 0
  have ha := congrArg Five.a hd
  have hb := congrArg Five.b hd
  have hc := congrArg Five.c hd
  have he := congrArg Five.e hd
  have hf := congrArg Five.d hd
  simp only [firstFive] at ha hb hc he hf
  have hH : hankel 3 (SharpBoundary.moments caputoTarget4 0) =
      momentMatrix3 d.a d.b d.c d.d d.e := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact ha | exact hb | exact hc | exact hf | exact he
  have hK : localizing 2 (SharpBoundary.moments caputoTarget4 0) =
      sym2 (d.b-d.c) (d.c-d.d) (d.d-d.e) := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact congrArg₂ (· - ·) hb hc
    · exact congrArg₂ (· - ·) hc hf
    · exact congrArg₂ (· - ·) hc hf
    · exact congrArg₂ (· - ·) hf he
  obtain ⟨h₁,h₂,h₃⟩ := target_leading_minors _ CaputoMomentAssembly.caputo_moment_box
  obtain ⟨h₄,h₅⟩ :=
    undisplaced_localizing_minors _ CaputoMomentAssembly.caputo_moment_box
  exact ⟨hH ▸ momentMatrix3_posDef h₁ h₂ h₃, hK ▸ sym2_posDef h₄ h₅⟩

/-- The capsule excludes every overlap between target and normalized rival
boxes up to the rational tolerance stated in the paper. -/
theorem caputo_no_ratio_overlap {δ : ℝ} (_hδ : 0 ≤ δ)
    (htol : δ ≤ (11875549 / 100000000000 : ℝ)) :
    ¬ ∃ v y : Fin (2*2) → ℝ, UniformSharp.Rival v ∧
      UniformSharp.InBox caputoTarget4 y (2*δ/(1-δ)) ∧
      UniformSharp.InBox v y (2*δ/(1-δ)) := by
  obtain ⟨r, hr, _, _, _, hiff⟩ := UniformSharp.sharp_box (n := 2) (by decide)
    caputoTarget4 caputo_target_posDef.1 caputo_target_posDef.2
  obtain ⟨s, hs, hlow, _⟩ := CaputoVerified.analytic_half_radius
  change IsLeast {t : ℝ | 0 < t ∧
    (hankel 3 (SharpBoundary.moments caputoTarget4 t)).det = 0} s at hs
  have heq : r = s := le_antisymm (hr.2 hs.1) (hs.2 hr.1)
  have hsmall : 2*δ/(1-δ) < (2375392080 / 10000000000000 : ℝ) := by
    apply (div_lt_iff₀ (by linarith)).mpr
    linarith
  rw [hiff, heq]
  exact not_le_of_gt (hsmall.trans hlow)

/-- An observable ratio-box rule. The fifth recorded ratio is kept in the
original data but only the first four are needed here. -/
def ratioRejects (δ : ℝ) (observed : Fin (2*2) → ℝ) : Prop :=
  ¬ ∃ v, UniformSharp.Rival v ∧ UniformSharp.InBox v observed (2*δ/(1-δ))

theorem ratio_rule_null_risk_zero {δ : ℝ} {ν y : Fin (2*2) → ℝ}
    (hν : UniformSharp.Rival ν) (hy : UniformSharp.InBox ν y (2*δ/(1-δ))) :
    ¬ ratioRejects δ y := by
  intro reject
  exact reject ⟨ν, hν, hy⟩

theorem ratio_rule_target_power_one {δ : ℝ} (hδ : 0 ≤ δ)
    (htol : δ ≤ (11875549 / 100000000000 : ℝ)) {y : Fin (2*2) → ℝ}
    (hy : UniformSharp.InBox caputoTarget4 y (2*δ/(1-δ))) : ratioRejects δ y := by
  rintro ⟨v, hν, hbox⟩
  exact caputo_no_ratio_overlap hδ htol ⟨v, y, hν, hy, hbox⟩

/-- The analytic target readings on the five-time uniform grid in units of A. -/
def caputoTarget5 : Fin 5 → ℝ :=
  ![1-CaputoVerified.moments.a, 1-CaputoVerified.moments.b,
    1-CaputoVerified.moments.c, 1-CaputoVerified.moments.d, 1-CaputoVerified.moments.e]

/-- The five determinant inputs are the integral-defined analytic
half-order readings, including q=5. -/
theorem five_analytic_reading_link (i : Fin 5) :
    caputoTarget5 i = scaledStep ((i.val+1 : ℕ) : ℝ) := by
  fin_cases i <;> rfl

#print axioms five_analytic_reading_link

def firstFour (y : Fin 5 → ℝ) : Fin (2*2) → ℝ := fun i =>
  y (Fin.castLE (by decide : 2*2 ≤ 5) i)

private theorem analytic_peak_data :
    (∀ i, 0 ≤ caputoTarget5 i) ∧ 0 < peak caputoTarget5 ∧
    firstFour (ratios caputoTarget5) = caputoTarget4 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := CaputoMomentAssembly.caputo_moment_box
  norm_num [momentIn, momentLower] at h₁ h₂ h₃ h₄ h₅
  have hp : peak caputoTarget5 = caputoTarget5 4 := by
    refine le_antisymm (peak_le ?_) (le_peak _ 4)
    intro i
    fin_cases i <;> simp [caputoTarget5, CaputoVerified.moments] <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [caputoTarget5, CaputoVerified.moments] <;> linarith
  · rw [hp]
    change 0 < 1 - CaputoMomentAssembly.caputoSample 5
    linarith
  · funext i
    simp only [firstFour, ratios, hp]
    fin_cases i <;> rfl

/-- The actual acquisition model feeds the observable ratio rule. The
five readings are positive apart from the modeled relative perturbations. -/
theorem analytic_observe_target_power_one {δ : ℝ} (hδ : 0 ≤ δ)
    (htol : δ ≤ (11875549 / 100000000000 : ℝ)) (noise : Fin 5 → ℝ)
    (hnoise : ∀ i, |noise i| ≤ 1) :
    ratioRejects δ (firstFour (ratios (observe caputoTarget5 noise δ))) := by
  obtain ⟨hn, hp, hnrm⟩ := analytic_peak_data
  have h :=
    normalization_error hδ (lt_of_le_of_lt htol (by norm_num)) hn hp
      (observe_mem hn hδ hnoise)
  refine ratio_rule_target_power_one hδ htol ?_
  intro i
  rw [← hnrm]
  exact h (Fin.castLE (by decide : 2*2 ≤ 5) i)

def twoModeMean (a x : Fin 2 → ℝ) (j : ℕ) : ℝ :=
  ∑ i, a i * (1-(x i)^j)

def twoModeTrace (a x : Fin 2 → ℝ) : Fin 5 → ℝ :=
  fun i => twoModeMean a x (i.val+1)

private theorem twoMode_peak (a x : Fin 2 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    peak (twoModeTrace a x) = twoModeMean a x 5 := by
  refine le_antisymm (peak_le ?_) (le_peak (twoModeTrace a x) (4 : Fin 5))
  intro j
  unfold twoModeTrace twoModeMean
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (pow_le_pow_of_le_one (hx i).1 (hx i).2 (by have := j.isLt; omega)) _) (ha i)

private theorem twoMode_normalized_rival (a x : Fin 2 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hp : 0 < twoModeMean a x 5) :
    UniformSharp.Rival (firstFour (ratios (twoModeTrace a x))) := by
  classical
  have hp' := twoMode_peak a x ha hx
  let M := twoModeMean a x 5
  let z := AlternatingCorner.withEndpoints 0 1 (firstFour (ratios (twoModeTrace a x)))
  have hz (j : Fin 6) : z j = twoModeMean a x j.val / M := by
    have hm : M / M = 1 := div_self hp.ne'
    fin_cases j
    · change 0 = twoModeMean a x 0 / M
      simp [twoModeMean]
    · change twoModeMean a x 1 / peak (twoModeTrace a x) = _
      rw [hp']
    · change twoModeMean a x 2 / peak (twoModeTrace a x) = _
      rw [hp']
    · change twoModeMean a x 3 / peak (twoModeTrace a x) = _
      rw [hp']
    · change twoModeMean a x 4 / peak (twoModeTrace a x) = _
      rw [hp']
    · exact hm.symm
  let S := Finset.univ.image x
  let weights (i : Fin 2) := a i * (1-x i) / M
  let w (u : ℝ) := ∑ i ∈ Finset.univ.filter (fun i => x i = u), weights i
  refine ⟨S, w, (Finset.card_image_le).trans (by simp), ?_, ?_, ?_⟩
  · exact fun u _ => Finset.sum_nonneg fun i _ =>
      div_nonneg (mul_nonneg (ha i) (sub_nonneg.mpr (hx i).2)) hp.le
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hx i
  · intro k hk
    have hgap : twoModeMean a x (k+1) / M - twoModeMean a x k / M =
        ∑ i, weights i * (x i)^k := by
      simp only [twoModeMean, ← sub_div, ← Finset.sum_sub_distrib,
        Finset.sum_div, weights, pow_succ]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hinc : RivalExclusion.increment z k =
        twoModeMean a x (k+1) / M - twoModeMean a x k / M := by
      unfold RivalExclusion.increment
      have hk' : k < 2*2+1 := by omega
      rw [dif_pos hk']
      exact congrArg₂ (· - ·) (hz (Fin.succ ⟨k, hk'⟩)) (hz (Fin.castSucc ⟨k, hk'⟩))
    change RivalExclusion.increment z k = atomicMoment S w k
    rw [hinc, hgap]
    symm
    unfold atomicMoment
    calc
      _ = ∑ u ∈ S, ∑ i ∈ Finset.univ.filter (fun i => x i=u), weights i * (x i)^k := by
        apply Finset.sum_congr rfl
        intro u hu
        dsimp only [w]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to
        (fun i hi => Finset.mem_image_of_mem x hi) _

/-- A zero peak is encoded as abstention. For positive traces, combine the
two-mode representation with the perturbation bound to prove zero null risk. -/
theorem twoMode_observe_null_risk_zero {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (a x : Fin 2 → ℝ) (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 < twoModeMean a x 5) (noise : Fin 5 → ℝ) (hnoise : ∀ i, |noise i| ≤ 1) :
    ¬ ratioRejects δ (firstFour (ratios (observe (twoModeTrace a x) noise δ))) := by
  have hn : ∀ j, 0 ≤ twoModeTrace a x j := by
    intro j
    unfold twoModeTrace twoModeMean
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (ha i) (sub_nonneg.mpr (pow_le_one₀ (hx i).1 (hx i).2))
  have hpeak : 0 < peak (twoModeTrace a x) := hp.trans_le (le_peak (twoModeTrace a x) (4 : Fin 5))
  have he := normalization_error hδ hδ' hn hpeak (observe_mem hn hδ hnoise)
  exact ratio_rule_null_risk_zero (twoMode_normalized_rival a x ha hx hp)
    (fun i => he (Fin.castLE (by decide : 2*2 ≤ 5) i))

/-- The complete observable decision abstains when a peak vanishes. -/
def rejectsFive (δ : ℝ) (y : Fin 5 → ℝ) : Prop :=
  0 < peak y ∧ ratioRejects δ (firstFour (ratios y))

theorem caputo_five_pointwise_power_one {δ : ℝ} (hδ : 0 ≤ δ)
    (htol : δ ≤ (11875549 / 100000000000 : ℝ)) (noise : Fin 5 → ℝ)
    (hnoise : ∀ i, |noise i| ≤ 1) :
    rejectsFive δ (observe caputoTarget5 noise δ) := by
  obtain ⟨hn, hp, _⟩ := analytic_peak_data
  have he := peak_error hδ (observe_mem hn hδ hnoise)
  have hlo : (1-δ)*peak caputoTarget5 ≤ peak (observe caputoTarget5 noise δ) := by
    linarith [(abs_le.mp he).1]
  refine ⟨(mul_pos (by linarith) hp).trans_le hlo, ?_⟩
  exact analytic_observe_target_power_one hδ htol noise hnoise

theorem two_mode_five_pointwise_risk_zero {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (a x : Fin 2 → ℝ) (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (noise : Fin 5 → ℝ) (hnoise : ∀ i, |noise i| ≤ 1) :
    ¬ rejectsFive δ (observe (twoModeTrace a x) noise δ) := by
  intro h
  by_cases hp : 0 < twoModeMean a x 5
  · exact twoMode_observe_null_risk_zero hδ hδ' a x ha hx hp noise hnoise h.2
  · have hn : ∀ j, 0 ≤ twoModeTrace a x j := by
      intro j
      unfold twoModeTrace twoModeMean
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (ha i) (sub_nonneg.mpr (pow_le_one₀ (hx i).1 (hx i).2))
    have hzero : ∀ j, twoModeTrace a x j = 0 := fun j =>
      le_antisymm ((le_peak _ j).trans (by rw [twoMode_peak a x ha hx]; exact le_of_not_gt hp)) (hn j)
    have hy : ∀ j, observe (twoModeTrace a x) noise δ j = 0 := by
      intro j
      simp [observe, hzero j]
    exact (not_lt_of_ge (peak_le (fun j => (hy j).le))) h.1

#print axioms caputo_five_pointwise_power_one
#print axioms two_mode_five_pointwise_risk_zero

#print axioms analytic_observe_target_power_one
#print axioms twoMode_observe_null_risk_zero

#print axioms caputo_target_posDef
#print axioms caputo_no_ratio_overlap
#print axioms ratio_rule_null_risk_zero
#print axioms ratio_rule_target_power_one
/-- A fixed target box gives a measurable test attaining the pointwise
five-reading risk and power bounds. It is contained in the general
rejection region obtained by testing all normalized null means. -/
def fiveTargetTest (δ : ℝ) (y : Fin 5 → ℝ) : Prop :=
  0 < peak y ∧ UniformSharp.InBox caputoTarget4 (firstFour (ratios y)) (2*δ/(1-δ))

/-- On the nonnegative-peak acquisition domain, the test needs only the
ratios. An all-zero record supplies the abstention symbol automatically. -/
theorem five_target_test_factors (δ : ℝ) (y : Fin 5 → ℝ) (hy : 0 ≤ peak y) :
    fiveTargetTest δ y ↔
      (∃ i, ratios y i = 1) ∧
        UniformSharp.InBox caputoTarget4 (firstFour (ratios y)) (2*δ/(1-δ)) := by
  have he : 0 < peak y ↔ ∃ i, ratios y i = 1 := by
    constructor
    · intro hp
      obtain ⟨i,hi⟩ := peak_attained y
      exact ⟨i,by simp [ratios,← hi,hp.ne']⟩
    · rintro ⟨i,hi⟩
      rcases lt_or_eq_of_le hy with hp | h0
      · exact hp
      · simp [ratios,← h0] at hi
  rw [fiveTargetTest,he]

theorem five_target_test_borel (δ : ℝ) : MeasurableSet {y | fiveTargetTest δ y} := by
  have hp : Continuous (peak (ι := Fin 5)) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ => continuous_apply i)
  have hc : MeasurableSet {y : Fin 5 → ℝ | 0 < peak y} :=
    measurableSet_lt measurable_const hp.measurable
  have hB (i : Fin 4) :
      MeasurableSet {y : Fin 5 → ℝ | |firstFour (ratios y) i-caputoTarget4 i| ≤ 2*δ/(1-δ)} := by
    have hr : Measurable (fun y : Fin 5 → ℝ => firstFour (ratios y) i) :=
      (continuous_apply _).measurable.div hp.measurable
    exact measurableSet_le (continuous_abs.measurable.comp (hr.sub measurable_const)) measurable_const
  have h := MeasurableSet.iInter hB
  have he : {y | fiveTargetTest δ y} = {y | 0 < peak y} ∩
      ⋂ i : Fin 4, {y : Fin 5 → ℝ | |firstFour (ratios y) i-caputoTarget4 i| ≤ 2*δ/(1-δ)} := by
    ext y
    simp [fiveTargetTest,UniformSharp.InBox]
  rw [he]
  exact hc.inter h

theorem five_target_test_power {δ : ℝ} (hδ : 0 ≤ δ)
    (htol : δ ≤ (11875549 / 100000000000 : ℝ)) (noise : Fin 5 → ℝ)
    (hnoise : ∀ i, |noise i| ≤ 1) : fiveTargetTest δ (observe caputoTarget5 noise δ) := by
  obtain ⟨hn,hp,hnrm⟩ := analytic_peak_data
  have hδ' : δ < 1 := htol.trans_lt (by norm_num)
  have hrel := observe_mem hn hδ hnoise
  have herror := normalization_error hδ hδ' hn hp hrel
  refine ⟨(caputo_five_pointwise_power_one hδ htol noise hnoise).1,fun i => ?_⟩
  rw [← hnrm]
  exact herror (Fin.castLE (by decide : 2*2 ≤ 5) i)

theorem five_target_test_risk {δ : ℝ} (hδ : 0 ≤ δ)
    (htol : δ ≤ (11875549 / 100000000000 : ℝ))
    (a x : Fin 2 → ℝ) (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (noise : Fin 5 → ℝ) (hnoise : ∀ i, |noise i| ≤ 1) :
    ¬ fiveTargetTest δ (observe (twoModeTrace a x) noise δ) := by
  intro h
  exact two_mode_five_pointwise_risk_zero hδ (htol.trans_lt (by norm_num)) a x ha hx noise hnoise
    ⟨h.1,ratio_rule_target_power_one hδ htol h.2⟩

#print axioms five_target_test_factors
#print axioms five_target_test_borel
#print axioms five_target_test_power
#print axioms five_target_test_risk


end
end Calipse
