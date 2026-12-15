import CalipseFourData
import CalipseScaledInputs

/-! Schur plateau enclosures for the three acquisition scales. -/
namespace Calipse

open CaputoRational
noncomputable section

def familyIndex (k : Fin 3) : Fin 4 → Fin 10 :=
  (![![0,1,2,3], ![3,4,5,6], ![6,7,8,9]] : Fin 3 → Fin 4 → Fin 10) k

def familyReads (k : Fin 3) (i : Fin 4) : ℝ :=
  scaledStep (scaledReadouts (familyIndex k i)).q

private def familyInterval (k : Fin 3) (i : Fin 4) : Enclosed :=
  let j := familyIndex k i
  let row := scaledReadouts j
  ⟨familyReads k i, row.lower, row.upper,
    (scaled_readout_certificate j).1, (scaled_readout_certificate j).2⟩

private def errorMultipliers (bits : Fin 4 → Bool) (i : Fin 4) : ℚ :=
  if bits i then 10001/9999 else 9999/10001

private def familyVertex (k : Fin 3) (bits : Fin 4 → Bool) (i : Fin 4) : Enclosed :=
  familyInterval k i * exactValue (errorMultipliers bits i)

def exactFamilyLo (k : Fin 3) : ℚ := ![0.67271807, 0.80756776, 0.89598392] k
def exactFamilyHi (k : Fin 3) : ℚ := ![0.67271809, 0.80756778, 0.89598394] k
def noisyFamilyCap (k : Fin 3) : ℚ := ![0.67786058, 0.81189362, 0.89974585] k

private theorem calc_num_val (v : Fin 4 → Enclosed) :
    (fourNum v).val = fourNum (fun i => (v i).val) := by
  simp only [fourNum, fourTerms, val_sub, val_mul, show ∀ a b : Enclosed,
    (a+b).val = a.val + b.val from fun _ _ => rfl]

private theorem calc_det_val (v : Fin 4 → Enclosed) :
    (fourDet v).val = fourDet (fun i => (v i).val) := by
  simp only [fourDet, fourTerms, val_sub, val_mul]

private theorem positive_val {x : Enclosed} (h : 0 < x.lo) : 0 < x.val := by
  have hh := lowerStrict x h
  simpa only [Rat.cast_zero] using hh

local macro "close_family_rational" : tactic => `(tactic|
  (simp only [familyInterval, familyVertex, fourDet, fourNum, fourTerms,
     lo_add, hi_add, lo_sub, hi_sub, lo_mul, hi_mul, exactValue]
   decide +kernel))

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 100000 in
theorem exact_family_schur_bracket (k : Fin 3) :
    (exactFamilyLo k : ℝ) ≤ schurValue (fourK (familyReads k)) (fourV (familyReads k)) ∧
      schurValue (fourK (familyReads k)) (fourV (familyReads k)) ≤ (exactFamilyHi k : ℝ) := by
  let v := familyInterval k
  have hd : 0 < (fourDet v).lo := by
    fin_cases k <;> dsimp only [v] <;> close_family_rational
  have hL : 0 < (fourNum v - exactValue (exactFamilyLo k) * fourDet v).lo := by
    fin_cases k <;> dsimp only [v] <;> close_family_rational
  have hU : 0 < (exactValue (exactFamilyHi k) * fourDet v - fourNum v).lo := by
    fin_cases k <;> dsimp only [v] <;> close_family_rational
  have hval : (fun i => (v i).val) = familyReads k := rfl
  have hDr := positive_val hd
  have hLr := positive_val hL
  have hUr := positive_val hU
  simp only [val_sub, val_mul, exactValue, calc_det_val, calc_num_val, hval] at hDr hLr hUr
  rw [four_schur_closed_formula _ hDr.ne']
  exact ⟨(le_div_iff₀ hDr).mpr (sub_nonneg.mp hLr.le),
    (div_le_iff₀ hDr).mpr (sub_nonneg.mp hUr.le)⟩

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 100000 in
private theorem family_vertex_rational (k : Fin 3) (bits : Fin 4 → Bool) :
    let v := familyVertex k bits
    (0 < ((v 0)-(v 1-v 0)).lo) ∧ (0 < (fourDet v).lo) ∧
      (0 < (exactValue (noisyFamilyCap k) * fourDet v - fourNum v).lo) := by
  -- The closed decision enumerates the sixteen sign vectors for each scale.
  revert bits
  fin_cases k <;> decide +kernel

/-- The same finite box proof applies to the three sets of acquisition
times, retaining the numerical precision needed for the plotted ranges. -/
theorem family_expanded_box_cap (k : Fin 3) (y : Fin 4 → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (familyReads k i * (9999/10001))
      (familyReads k i * (10001/9999))) :
    (fourK y).PosDef ∧ schurValue (fourK y) (fourV y) ≤ (noisyFamilyCap k : ℝ) := by
  apply rectangular_schur_cap fourK fourV _ _ _ _ _ hy
  intro z hz
  classical
  let bits (i : Fin 4) : Bool := decide (z i = familyReads k i * (10001/9999))
  let v := familyVertex k bits
  have he : (fun i => (v i).val) = z := by
    funext i
    change (familyReads k i : ℝ) * (errorMultipliers bits i : ℝ) = z i
    rcases hz i with hl | hu
    · by_cases eq : z i = familyReads k i * (10001/9999)
      · simp [bits, eq, errorMultipliers]
      · rw [errorMultipliers, show bits i = false from decide_eq_false eq]
        simp only [Bool.false_eq_true, if_false, Rat.cast_div, Rat.cast_ofNat]
        exact hl.symm
    · simp [bits, hu, errorMultipliers]
  have h := family_vertex_rational k bits
  change 0 < ((v 0)-(v 1-v 0)).lo ∧ 0 < (fourDet v).lo ∧
      0 < (exactValue (noisyFamilyCap k) * fourDet v - fourNum v).lo at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hA := positive_val h₁
  have hD := positive_val h₂
  have hP := positive_val h₃
  have hv (i : Fin 4) : (v i).val = z i := congrFun he i
  simp only [val_sub, hv] at hA
  simp only [val_sub, val_mul, exactValue, calc_det_val, calc_num_val, he] at hD hP
  refine ⟨sym2_posDef hA hD, ?_⟩
  rw [four_schur_closed_formula z hD.ne']
  exact (div_le_iff₀ hD).mpr (sub_nonneg.mp hP.le)

def referenceTraceWidth (i : Fin 3) : ℚ := ![0.001,0.001377078247,0.001377229310] i
def referenceTraceCap (i : Fin 3) : ℚ := ![0.89186,0.999998,1.000070] i

def traceMultiplier (δ : ℚ) (high : Bool) : ℚ :=
  if high then (1+δ)/(1-δ) else (1-δ)/(1+δ)

private def sensitivityVertex (i : Fin 3) (bits : Fin 4 → Bool) (j : Fin 4) : Enclosed :=
  familyInterval 1 j * exactValue (traceMultiplier (referenceTraceWidth i) (bits j))

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 100000 in
private theorem sensitivity_vertex_rational (i : Fin 3) (bits : Fin 4 → Bool) :
    let v := sensitivityVertex i bits
    (0 < ((v 0)-(v 1-v 0)).lo) ∧ (0 < (fourDet v).lo) ∧
      (0 < (exactValue (referenceTraceCap i) * fourDet v - fourNum v).lo) := by
  revert bits
  fin_cases i <;> decide +kernel

/-- Certified upper caps over the entire expanded target box.
The first row verifies the 0.1% trace-error power readout. -/
theorem reference_trace_sensitivity_cap (i : Fin 3) (y : Fin 4 → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (familyReads 1 j * (traceMultiplier (referenceTraceWidth i) false : ℝ))
      (familyReads 1 j * (traceMultiplier (referenceTraceWidth i) true : ℝ))) :
    (fourK y).PosDef ∧ schurValue (fourK y) (fourV y) ≤ (referenceTraceCap i : ℝ) := by
  apply rectangular_schur_cap fourK fourV _ _ _ _ _ hy
  intro z hz
  classical
  let bits (j : Fin 4) : Bool := decide
    (z j = familyReads 1 j * (traceMultiplier (referenceTraceWidth i) true : ℝ))
  let v := sensitivityVertex i bits
  have he : (fun j => (v j).val) = z := by
    funext j
    change familyReads 1 j * (traceMultiplier (referenceTraceWidth i) (bits j) : ℝ) = z j
    rcases hz j with hl | hu
    · by_cases eq : z j = familyReads 1 j * (traceMultiplier (referenceTraceWidth i) true : ℝ)
      · rw [show bits j = true from decide_eq_true eq]
        exact eq.symm
      · rw [show bits j = false from decide_eq_false eq]
        exact hl.symm
    · rw [show bits j = true from decide_eq_true hu]
      exact hu.symm
  have h := sensitivity_vertex_rational i bits
  change 0 < ((v 0)-(v 1-v 0)).lo ∧ 0 < (fourDet v).lo ∧
      0 < (exactValue (referenceTraceCap i) * fourDet v - fourNum v).lo at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hA := positive_val h₁
  have hD := positive_val h₂
  have hP := positive_val h₃
  have hv (j : Fin 4) : (v j).val = z j := congrFun he j
  simp only [val_sub,hv] at hA
  simp only [val_sub,val_mul,exactValue,calc_det_val,calc_num_val,he] at hD hP
  refine ⟨sym2_posDef hA hD,?_⟩
  rw [four_schur_closed_formula z hD.ne']
  exact (div_le_iff₀ hD).mpr (sub_nonneg.mp hP.le)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The alternating corner at the upper trace tolerance already yields
a Schur value above the target plateau. This is a limit on the certificate. -/
theorem reference_trace_sensitivity_witness :
    ∃ bits : Fin 4 → Bool,
      let y (j : Fin 4) := familyReads 1 j * (traceMultiplier (referenceTraceWidth 2) (bits j) : ℝ)
      1 < schurValue (fourK y) (fourV y) := by
  let bits : Fin 4 → Bool := ![false,true,false,true]
  let v := sensitivityVertex 2 bits
  have hd : 0 < (fourDet v).lo := by decide +kernel
  have hn : 0 < (fourNum v - fourDet v).lo := by decide +kernel
  let y (j : Fin 4) := familyReads 1 j * (traceMultiplier (referenceTraceWidth 2) (bits j) : ℝ)
  have he : (fun j => (v j).val) = y := rfl
  have hD := positive_val hd
  have hP := positive_val hn
  simp only [val_sub,calc_det_val,calc_num_val,he] at hD hP
  refine ⟨bits,?_⟩
  change 1 < schurValue (fourK y) (fourV y)
  rw [four_schur_closed_formula y hD.ne',lt_div_iff₀ hD,one_mul]
  exact sub_pos.mp hP

#print axioms reference_trace_sensitivity_cap
#print axioms reference_trace_sensitivity_witness

#print axioms exact_family_schur_bracket
#print axioms family_expanded_box_cap

end
end Calipse
