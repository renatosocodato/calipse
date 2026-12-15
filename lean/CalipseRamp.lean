import CalipseExponential

/-! Identification in the closed normalized model, including its endpoint
ramp. Differentiating once removes the linear term in observation time. -/
namespace Calipse

open Finset Set

noncomputable section

private theorem ordered_rolle_points {n : ℕ} (f : ℝ → ℝ) (hf : Continuous f)
    (z : Fin (n+1) → ℝ) (hm : StrictMono z) (hz : ∀ i, f (z i) = 0) :
    ∃ w : Fin n → ℝ, StrictMono w ∧ ∀ i, deriv f (w i) = 0 := by
  have he (i : Fin n) : ∃ w ∈ Ioo (z i.castSucc) (z i.succ), deriv f w = 0 :=
    exists_deriv_eq_zero (hm (show i.castSucc < i.succ from Nat.lt_succ_self _))
      hf.continuousOn ((hz i.castSucc).trans (hz i.succ).symm)
  choose w hw hder using he
  refine ⟨w,fun i j hij => ?_,hder⟩
  exact ((hw i).2.trans_le (hm.monotone (show i.succ ≤ j.castSucc from hij))).trans (hw j).1

private theorem strictMono_cons_zero {n : ℕ} {times : Fin n → ℝ}
    (ht : StrictMono times) (htpos : ∀ i, 0 < times i) :
    StrictMono (Fin.cons (0 : ℝ) times) := by
  intro i j hij
  revert hij
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · exact fun hij => (lt_irrefl (0 : Fin (n+1)) hij).elim
    · exact fun _ => htpos j'
  · refine Fin.cases ?_ (fun j' => ?_) j
    · exact fun hij => (Nat.not_lt_zero _ hij).elim
    · exact fun hij => ht (Fin.succ_lt_succ_iff.mp hij)

def signedStepRamp (s : Finset ℝ) (c : ℝ → ℝ) (jump ramp t : ℝ) : ℝ :=
  signedStep s c jump t + ramp*t

/-- Distinct positive observation times identify the closed visible signed
spectrum. A jump and a ramp each consume one slot when present. -/
theorem closed_visible_weights_unique {s : Finset ℝ} (c : ℝ → ℝ) (jump ramp : ℝ)
    (hneg : ∀ a ∈ s, a < 0) {n : ℕ} (times : Fin n → ℝ) (ht : StrictMono times)
    (htpos : ∀ i, 0 < times i)
    (hcard : s.card + (if jump = 0 then 0 else 1) + (if ramp = 0 then 0 else 1) ≤ n)
    (hmatch : ∀ i, signedStepRamp s c jump ramp (times i) = 0) :
    jump = 0 ∧ ramp = 0 ∧ ∀ a ∈ s, c a = 0 := by
  classical
  by_cases hr : ramp = 0
  · subst ramp
    have hc := arbitrary_visible_weights_unique c jump hneg times ht htpos
      (by simpa using hcard) (by simpa [signedStepRamp] using hmatch)
    exact ⟨hc.1,rfl,hc.2⟩
  exfalso
  have h0 : (0 : ℝ) ∉ s := fun hs => (lt_irrefl _) (hneg 0 hs)
  let d (a : ℝ) := if a = 0 then ramp else -a*c a
  let f := signedStepRamp s c jump ramp
  have hh (t : ℝ) : HasDerivAt f (exponentialSum (insert 0 s) d t) t := by
    have hsum : HasDerivAt (fun x => ∑ a ∈ s, c a*(1-Real.exp (a*x)))
        (∑ a ∈ s, (-a*c a)*Real.exp (a*t)) t := by
      apply HasDerivAt.fun_sum
      intro a _
      have h := ((((hasDerivAt_id t).const_mul a).exp).const_sub (1 : ℝ)).const_mul (c a)
      have he : c a * -(Real.exp (a*t) * a) = (-a*c a)*Real.exp (a*t) := by ring
      simpa only [id_eq,mul_one,he] using h
    rw [exponentialSum,Finset.sum_insert h0]
    simp only [d, if_pos rfl, zero_mul, Real.exp_zero, mul_one]
    rw [Finset.sum_congr rfl (fun a ha => by rw [if_neg (hneg a ha).ne])]
    unfold f signedStepRamp signedStep
    have hd := (hsum.const_add jump).add ((hasDerivAt_id t).const_mul ramp)
    have he := hd.congr_of_eventuallyEq (f := fun u => jump +
      (∑ a ∈ s,c a*(1-Real.exp (a*u))) + ramp*u) (Filter.Eventually.of_forall (fun _ => rfl))
    simpa only [mul_one,add_comm] using he
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt
  have hforce {m : ℕ} (z : Fin (m+1) → ℝ) (hm : StrictMono z)
      (hz : ∀ i, f (z i) = 0) (hc : s.card+1 ≤ m) : False := by
    obtain ⟨w,hw,hwd⟩ := ordered_rolle_points f hf z hm hz
    have hd := exponential_coefficients_zero d
      (by simpa only [Finset.card_insert_of_notMem h0] using hc)
      w hw (fun i => (hh (w i)).deriv.symm.trans (hwd i))
    exact hr (by simpa [d] using hd 0 (Finset.mem_insert_self _ _))
  by_cases hJ : jump = 0
  · apply hforce (Fin.cons 0 times) (strictMono_cons_zero ht htpos) _
      (by simpa [hJ,hr] using hcard)
    intro i
    refine Fin.cases ?_ (fun j => hmatch j) i
    simp [f,signedStepRamp,signedStep,hJ]
  · have hc : s.card+2 ≤ n := by
      simp only [if_neg hJ,if_neg hr] at hcard
      omega
    cases n with
    | zero => omega
    | succ m => exact hforce times ht hmatch (by omega)

#print axioms closed_visible_weights_unique

end
end Calipse
