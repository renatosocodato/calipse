import CaputoVerified
import CalipsePower
import CalipseMatrix
import CalipseSchur
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Exact interval checks for the four-reading power plot at κ = 1. -/
namespace Calipse

open CaputoRational

noncomputable section

/-- Entries of the linear system and its Schur numerator and denominator. -/
def fourTerms {α : Type*} [Sub α] (y : Fin 4 → α) : α × α × α × α × α :=
  let v₀ := y 0
  let v₁ := y 1 - y 0
  let d₂ := y 2 - y 1
  let d₃ := y 3 - y 2
  (v₀, v₁, v₀-v₁, v₁-d₂, d₂-d₃)

def fourDet {α : Type*} [Sub α] [Mul α] (y : Fin 4 → α) : α :=
  let (_, _, a, b, c) := fourTerms y
  a*c-b*b

def fourNum {α : Type*} [Add α] [Sub α] [Mul α] (y : Fin 4 → α) : α :=
  let (v, w, a, b, c) := fourTerms y
  c*v*v - (b*v*w + b*v*w) + a*w*w

private def Enclosed.readings (m : Five ℝ) (h : MomentBox m) : Fin 4 → Enclosed :=
  ![exactValue 1 - ofMoment h.1, exactValue 1 - ofMoment h.2.1,
    exactValue 1 - ofMoment h.2.2.1, exactValue 1 - ofMoment h.2.2.2.1]

def fourReads (m : Five ℝ) : Fin 4 → ℝ := ![1-m.a, 1-m.b, 1-m.c, 1-m.d]

private theorem read_values (m : Five ℝ) (h : MomentBox m) :
    (fun i => (Enclosed.readings m h i).val) = fourReads m := by
  funext i
  fin_cases i <;> simp [Enclosed.readings, fourReads, val_sub, exactValue, ofMoment]

private theorem val_add (x y : Enclosed) : (x+y).val = x.val+y.val := rfl

private theorem val_fourDet (y : Fin 4 → Enclosed) :
    (fourDet y).val = fourDet (fun i => (y i).val) := by
  simp only [fourDet, fourTerms, val_mul, val_sub]

private theorem val_fourNum (y : Fin 4 → Enclosed) :
    (fourNum y).val = fourNum (fun i => (y i).val) := by
  simp only [fourNum, fourTerms, val_add, val_mul, val_sub]

private def ratioAt (wide : Bool) : ℚ := if wide then 10001/9999 else 9999/10001

/-- The selected upper or lower scaled coordinate of the expanded box. -/
def referenceVertex (m : Five ℝ) (signs : Bool × Bool × Bool × Bool) : Fin 4 → ℝ :=
  fun i => fourReads m i * (![ratioAt signs.1, ratioAt signs.2.1,
    ratioAt signs.2.2.1, ratioAt signs.2.2.2] i : ℚ)

private def intervalVertex (m : Five ℝ) (h : MomentBox m)
    (signs : Bool × Bool × Bool × Bool) : Fin 4 → Enclosed :=
  fun i => Enclosed.readings m h i * exactValue (![ratioAt signs.1, ratioAt signs.2.1,
    ratioAt signs.2.2.1, ratioAt signs.2.2.2] i)

private theorem vertex_values (m : Five ℝ) (h : MomentBox m)
    (signs : Bool × Bool × Bool × Bool) :
    (fun i => (intervalVertex m h signs i).val) = referenceVertex m signs := by
  funext i
  simp [intervalVertex, referenceVertex, val_mul, exactValue, ← read_values m h]

-- Rational projection lemmas keep analytic sample symbols out of kernel decisions.
private def loRead (i : Fin 4) : ℚ := ![
  1-427583576155808/1000000000000000, 1-336204002446342/1000000000000000,
  1-287341249533457/1000000000000000, 1-255395676310506/1000000000000000] i

private def hiRead (i : Fin 4) : ℚ := ![
  1-427583576155807/1000000000000000, 1-336204002446341/1000000000000000,
  1-287341249533456/1000000000000000, 1-255395676310505/1000000000000000] i

private theorem lo_read (m : Five ℝ) (h : MomentBox m) (i : Fin 4) :
    (Enclosed.readings m h i).lo = loRead i := by
  fin_cases i <;> rfl

private theorem hi_read (m : Five ℝ) (h : MomentBox m) (i : Fin 4) :
    (Enclosed.readings m h i).hi = hiRead i := by
  fin_cases i <;> rfl

local macro "close_rational_box" : tactic => `(tactic|
  (simp only [intervalVertex, fourDet, fourNum, fourTerms, lo_read, hi_read,
     lo_add, hi_add, lo_sub, hi_sub, lo_mul, hi_mul, exactValue]
   decide +kernel))

set_option maxHeartbeats 1500000 in
/-- Each of the 16 Schur caps stays below 0.8119 in the larger target box.
The determinant and first minor are both strictly positive. -/
theorem reference_vertex_caps (m : Five ℝ) (h : MomentBox m)
    (signs : Bool × Bool × Bool × Bool) :
    let y := referenceVertex m signs
    let (_, _, a, _, _) := fourTerms y
    0 < a ∧ 0 < fourDet y ∧
      fourNum y ≤ (8119/10000 : ℝ) * fourDet y := by
  let v := intervalVertex m h signs
  have hv := vertex_values m h signs
  rw [← hv]
  change 0 < (((v 0)-(v 1-v 0)).val) ∧
    0 < fourDet (fun i => (v i).val) ∧
    fourNum (fun i => (v i).val) ≤ (8119/10000 : ℝ) * fourDet (fun i => (v i).val)
  rw [← val_fourDet, ← val_fourNum]
  have hfirst : (0 : ℚ) < ((v 0)-(v 1-v 0)).lo := by
    rcases signs with ⟨s₁,s₂,s₃,s₄⟩
    cases s₁ <;> cases s₂ <;> cases s₃ <;> cases s₄ <;> dsimp only [v] <;> close_rational_box
  have hdet : (0 : ℚ) < (fourDet v).lo := by
    rcases signs with ⟨s₁,s₂,s₃,s₄⟩
    cases s₁ <;> cases s₂ <;> cases s₃ <;> cases s₄ <;> dsimp only [v] <;> close_rational_box
  have hcap : (0 : ℚ) < (exactValue (8119/10000) * fourDet v - fourNum v).lo := by
    rcases signs with ⟨s₁,s₂,s₃,s₄⟩
    cases s₁ <;> cases s₂ <;> cases s₃ <;> cases s₄ <;> dsimp only [v] <;> close_rational_box
  have h := lowerStrict _ hcap
  simp only [Rat.cast_zero, val_sub, val_mul, exactValue, Rat.cast_div, Rat.cast_ofNat] at h
  exact ⟨by simpa using lowerStrict _ hfirst, by simpa using lowerStrict _ hdet, sub_nonneg.mp h.le⟩

set_option maxHeartbeats 1500000 in
/-- Sufficient outward rounding for the exact-trace upper power bound. -/
theorem reference_exact_schur_lower (m : Five ℝ) (h : MomentBox m) :
    0 < fourDet (fourReads m) ∧
    (80755/100000 : ℝ) * fourDet (fourReads m) ≤ fourNum (fourReads m) := by
  let v := Enclosed.readings m h
  rw [← read_values m h, ← val_fourDet, ← val_fourNum]
  have hdet : (0 : ℚ) < (fourDet v).lo := by dsimp only [v]; close_rational_box
  have hp : (0 : ℚ) < (fourNum v - exactValue (80755/100000) * fourDet v).lo :=
    by dsimp only [v]; close_rational_box
  have hl := lowerStrict _ hp
  simp only [Rat.cast_zero, val_sub, val_mul, exactValue, Rat.cast_div, Rat.cast_ofNat] at hl
  exact ⟨by simpa using lowerStrict _ hdet, sub_nonneg.mp hl.le⟩

/-- The rounded power values follow monotonically from the certified
plateau limits, for the additive calibration half-width A/4. -/
theorem four_read_power_at_caps {p0 cap : ℝ} (hp0 : (80755/100000 : ℝ) ≤ p0)
    (hp1 : p0 ≤ 1) (hc : cap ≤ (8119/10000 : ℝ)) :
    (4262/10000 : ℝ) ≤ uniformTail 1 (1/4) (additiveCutoff cap (1/4) (1/20)) ∧
      uniformTail 1 (1/4) (additiveCutoff p0 (1/4) (1/20)) ≤ (4349/10000 : ℝ) := by
  rw [additive_uniform_power (hc.trans (by norm_num)) (by norm_num) (by norm_num),
    additive_uniform_power hp1 (by norm_num) (by norm_num)]
  have he (p : ℝ) : 1/20 + (1-p)/(2*(1/4)) = 1/20 + 2*(1-p) := by ring
  simp only [he]
  refine ⟨le_min (by norm_num) (by linarith), (min_le_right ..).trans ?_⟩
  linarith

def fourV : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun y := let (v, w, _, _, _) := fourTerms y; ![v,w]
  map_add' y z := by
    ext i
    fin_cases i <;> simp [fourTerms, Pi.add_apply]
    ring
  map_smul' c y := by
    ext i
    fin_cases i <;> simp [fourTerms, Pi.smul_apply, smul_eq_mul]
    ring

def fourK : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun y := let (_, _, a, b, c) := fourTerms y; sym2 a b c
  map_add' y z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fourTerms, sym2, Pi.add_apply, Matrix.add_apply] <;> ring
  map_smul' c y := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals (simp [fourTerms, sym2, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring)

open Matrix in
theorem four_schur_closed_formula (y : Fin 4 → ℝ) (hd : fourDet y ≠ 0) :
    schurValue (fourK y) (fourV y) = fourNum y / fourDet y := by
  let v := (fourTerms y).1
  let w := (fourTerms y).2.1
  let a := (fourTerms y).2.2.1
  let b := (fourTerms y).2.2.2.1
  let c := (fourTerms y).2.2.2.2
  let den := fourDet y
  let answer : Fin 2 → ℝ := ![(c*v-b*w)/den,(a*w-b*v)/den]
  have hD : (fourK y).det = den := by
    simp [fourK, fourDet, sym2, det_fin_two, den]
  have he : fourK y *ᵥ answer = fourV y := by
    ext i
    fin_cases i <;>
      simp [fourK, fourV, answer, sym2, mulVec, dotProduct, Fin.sum_univ_two]
    all_goals field_simp [show den ≠ 0 from hd]
    all_goals simp only [den, fourDet, v, w, a, b, c]
    all_goals ring
  have hsol : (fourK y)⁻¹ *ᵥ fourV y = answer := by
    rw [← he, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hD ▸ hd)), one_mulVec]
  unfold schurValue
  rw [hsol]
  simp [fourV, fourNum, answer, dotProduct, Fin.sum_univ_two]
  field_simp [show den ≠ 0 from hd]
  simp only [v, w, a, b, c, den]
  ring

/-- This assertion connects the analytic four readings, the entire expanded
trace box, and the reported upper bound for the Schur plateau. -/
theorem reference_box_cap (m : Five ℝ) (h : MomentBox m)
    (y : Fin 4 → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (fourReads m i * (9999/10001))
      (fourReads m i * (10001/9999))) :
    (fourK y).PosDef ∧ schurValue (fourK y) (fourV y) ≤ (8119/10000 : ℝ) := by
  apply rectangular_schur_cap fourK fourV _ _ _ _ _ hy
  intro z hz
  classical
  let sign (i : Fin 4) : Bool := decide (z i = fourReads m i * (10001/9999))
  have hz' : z = referenceVertex m (sign 0, sign 1, sign 2, sign 3) := by
    funext i
    have his : (![ratioAt (sign 0), ratioAt (sign 1), ratioAt (sign 2), ratioAt (sign 3)] i :
        ℚ) = ratioAt (sign i) := by fin_cases i <;> rfl
    unfold referenceVertex
    simp only [his]
    rcases hz i with hl | hu
    · by_cases eq : z i = fourReads m i * (10001/9999)
      · simp [sign, eq, ratioAt]
      · simpa [sign, eq, ratioAt] using hl
    · simp [sign, hu, ratioAt]
  obtain ⟨ha, hd, hc⟩ := reference_vertex_caps m h (sign 0, sign 1, sign 2, sign 3)
  rw [← hz'] at ha hd hc
  refine ⟨sym2_posDef ha hd, ?_⟩
  rw [four_schur_closed_formula z hd.ne']
  exact (div_le_iff₀ hd).mpr hc

#print axioms four_schur_closed_formula
#print axioms reference_box_cap

#print axioms reference_vertex_caps
#print axioms reference_exact_schur_lower
#print axioms four_read_power_at_caps

end
end Calipse
