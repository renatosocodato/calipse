import CalipseSpectralLaw
import CalipseFamilyData
import CalipseUniformPlateau
import CalipseAssumptions

/-! Connect the analytic family, the uniform-grid rival and the exact
Schur value to the same four observed time indices. -/
namespace Calipse

open CaputoRational MeasureTheory Set Matrix
noncomputable section

def familyKappa : Fin 3 → ℚ := ![1/2,1,2]

theorem family_reads_are_uniform_moments (k : Fin 3) (i : Fin 4) :
    familyReads k i = 1 - TargetPositivity.moment (halfOrderLaw (familyKappa k)) (i.val+1) := by
  have ht : (0 : ℝ) < ((i.val+1 : ℕ) : ℝ) := by positivity
  have h := half_order_mean_from_measure (familyKappa k) ((i.val+1 : ℕ) : ℝ) ht
  simp only [Real.rpow_natCast] at h
  have hi : Integrable (fun x : TargetPositivity.UnitInterval => (x : ℝ)^(i.val+1))
      (halfOrderLaw (familyKappa k)) :=
    (continuous_subtype_val.pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul] at h
  change 1 - TargetPositivity.moment (halfOrderLaw (familyKappa k)) (i.val+1) = _ at h
  rw [h]
  unfold familyReads
  have hq : (scaledReadouts (familyIndex k i)).q =
      (familyKappa k)^2*((i.val+1 : ℕ) : ℚ) := by
    fin_cases k <;> fin_cases i <;> decide +kernel
  congr 1
  exact_mod_cast hq

theorem fourK_of_modes (a x : Fin 2 → ℝ) :
    fourK (fun i => uniformStep a x (i.val+1)) = plateauBlock 2 (uniformStep a x) := by
  have hzero : uniformStep a x 0 = 0 := by simp [uniformStep]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fourK,fourTerms,sym2,plateauBlock,increments,hzero]

theorem fourV_of_modes (a x : Fin 2 → ℝ) :
    fourV (fun i => uniformStep a x (i.val+1)) = plateauVector 2 (uniformStep a x) := by
  have hzero : uniformStep a x 0 = 0 := by simp [uniformStep]
  ext i
  fin_cases i <;> simp [fourV,fourTerms,plateauVector,increments,hzero]

/-- Every mean-compatible two-mode candidate in the certified box has a
plateau below the reported family cap, without needing to identify rates. -/
theorem family_noisy_compatible_plateau (k : Fin 3) (a x : Fin 2 → ℝ)
    (hy : ∀ i : Fin 4, uniformStep a x (i.val+1) ∈
      Icc (familyReads k i * (9999/10001)) (familyReads k i * (10001/9999))) :
    (∑ i, a i) ≤ (noisyFamilyCap k : ℝ) := by
  obtain ⟨hK,hP⟩ := family_expanded_box_cap k _ hy
  rw [fourK_of_modes] at hK hP
  rw [fourV_of_modes,plateau_from_matching_readings a x hK] at hP
  exact hP

/-- Each row of the calibration figure has an actual positive two-mode
absolute match and its certified lower plateau. -/
theorem family_absolute_match (k : Fin 3) :
    ∃ (a x : Fin 2 → ℝ),
      (∀ i, 0 < a i ∧ x i ∈ Ioo (0 : ℝ) 1) ∧ Function.Injective x ∧
      (∑ i,a i) ∈ Ioo (0 : ℝ) 1 ∧
      (∀ i : Fin 4, familyReads k i = uniformStep a x (i.val+1)) ∧
      (exactFamilyLo k : ℝ) ≤ ∑ i,a i ∧ (∑ i,a i) ≤ (exactFamilyHi k : ℝ) := by
  classical
  have hk : 0 < (familyKappa k : ℝ) := by fin_cases k <;> norm_num [familyKappa]
  let μ := halfOrderLaw (familyKappa k)
  obtain ⟨S, w, p, hp, hp', hc, hsupport, hm, hstep⟩ :=
    uniform_probability_rival (n := 2) (by norm_num) μ (half_order_measure_infinite_support _ hk)
  let e := (S.orderIsoOfFin hc).toEquiv
  let a (i : Fin 2) := w (e i : ℝ)
  let x (i : Fin 2) := (e i : ℝ)
  have he : (∑ i, a i) = p := by
    change (∑ i, w (e i : ℝ)) = _
    exact (e.sum_comp (fun j : S => w (j : ℝ))).trans ((S.sum_coe_sort w).trans hm)
  have hmean (i : Fin 4) : familyReads k i = uniformStep a x (i.val+1) := by
    rw [family_reads_are_uniform_moments,hstep _ (by have := i.isLt; omega)]
    unfold uniformStep
    change _ = ∑ j, w (e j : ℝ)*(1-(e j : ℝ)^(i.val+1))
    symm
    exact (e.sum_comp (fun j : S => w (j : ℝ)*(1-(j : ℝ)^(i.val+1)))).trans
      (S.sum_coe_sort (fun x => w x*(1-x^(i.val+1))))
  have hs : ∀ i : Fin 4, uniformStep a x (i.val+1) ∈
      Icc (familyReads k i * (9999/10001)) (familyReads k i * (10001/9999)) := by
    intro i
    rw [← hmean i]
    have hpos : 0 ≤ familyReads k i := by
      rw [hmean i]
      apply Finset.sum_nonneg
      intro j _
      have hx := (hsupport _ (e j).2).2
      exact mul_nonneg (hsupport _ (e j).2).1.le
        (sub_nonneg.mpr (pow_le_one₀ hx.1.le hx.2.le))
    constructor
    · exact mul_le_of_le_one_right hpos (by norm_num)
    · exact le_mul_of_one_le_right hpos (by norm_num)
  have hpd := (family_expanded_box_cap k _ hs).1
  rw [fourK_of_modes] at hpd
  have hSchur := exact_family_schur_bracket k
  have hF : familyReads k = fun i => uniformStep a x (i.val+1) := funext hmean
  rw [hF,fourK_of_modes,fourV_of_modes,plateau_from_matching_readings a x hpd] at hSchur
  exact ⟨a,x,fun i => hsupport _ (e i).2,
    fun _ _ h => e.injective (Subtype.ext h), he.symm ▸ ⟨hp,hp'⟩,hmean,hSchur.1,hSchur.2⟩

private theorem family_proportional_match (k : Fin 3) :
    ∃ (a x : Fin 2 → ℝ) (scale : ℝ), 0 < scale ∧
      (∀ i, 0 < a i ∧ x i ∈ Ioo (0 : ℝ) 1) ∧ (∑ i,a i) = 1 ∧
      (∀ i : Fin 4, uniformStep a x (i.val+1) = scale * familyReads k i) := by
  obtain ⟨a,x,ha,_,hp,hm,_,_⟩ := family_absolute_match k
  let scale := (∑ i,a i)⁻¹
  have hs : 0 < scale := inv_pos.mpr hp.1
  let b (i : Fin 2) := scale*a i
  have hb : (∑ i,b i) = 1 := by
    change (∑ i,scale*a i) = 1
    rw [← Finset.mul_sum,inv_mul_cancel₀ hp.1.ne']
  have he (i : Fin 4) : uniformStep b x (i.val+1) = scale*familyReads k i := by
    rw [hm,uniformStep,uniformStep,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold b
    ring
  exact ⟨b, x, scale, hs, fun i => ⟨mul_pos hs (ha i).1, (ha i).2⟩, hb, he⟩

/-- The rescaled four-reading null has the target plateau and the same
law for the retained normalized record under multiplicative noise. -/
theorem four_ratio_matched_law {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (k : Fin 3) (δ : ℝ) (noise : Ω → Fin 4 → ℝ) (calibration : Ω → ℝ) :
    ∃ (a x : Fin 2 → ℝ), (∀ i, 0 < a i ∧ x i ∈ Ioo (0 : ℝ) 1) ∧ (∑ i,a i) = 1 ∧
      Measure.map (fun ω => (ratios (observe (fun i : Fin 4 =>
        uniformStep a x (i.val+1)) (noise ω) δ), calibration ω)) m =
      Measure.map (fun ω => (ratios (observe (familyReads k) (noise ω) δ),calibration ω)) m := by
  obtain ⟨a, x, scale, hs, ha, hp, he⟩ := family_proportional_match k
  refine ⟨a, x, ha, hp, ?_⟩
  simp_rw [he]
  exact proportional_pushforward m (familyReads k) noise δ hs calibration

/-- The ratio-matched null also works across distinct probability spaces
with the same joint multiplier and calibration law. -/
theorem four_ratio_matched_joint_law {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    (m₀ : Measure Ω₀) (m₁ : Measure Ω₁) (k : Fin 3) (δ : ℝ)
    (input₀ : Ω₀ → (Fin 4 → ℝ) × ℝ) (input₁ : Ω₁ → (Fin 4 → ℝ) × ℝ)
    (h₀ : Measurable input₀) (h₁ : Measurable input₁)
    (hJoint : Measure.map input₀ m₀ = Measure.map input₁ m₁) :
    ∃ (a x : Fin 2 → ℝ), (∀ i, 0 < a i ∧ x i ∈ Ioo (0 : ℝ) 1) ∧ (∑ i,a i) = 1 ∧
      Measure.map (fun ω => (ratios (observe (fun i : Fin 4 =>
        uniformStep a x (i.val+1)) (input₀ ω).1 δ), (input₀ ω).2)) m₀ =
      Measure.map (fun ω => (ratios (observe (familyReads k) (input₁ ω).1 δ),
        (input₁ ω).2)) m₁ := by
  obtain ⟨a, x, scale, hs, ha, hp, he⟩ := family_proportional_match k
  refine ⟨a, x, ha, hp, ?_⟩
  simp_rw [he]
  exact proportional_shared_joint_law m₀ m₁ (familyReads k) δ hs input₀ input₁ h₀ h₁ hJoint

#print axioms four_ratio_matched_law

#print axioms family_absolute_match
#print axioms family_noisy_compatible_plateau

end
end Calipse
