import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort

/-! The Rolle induction for the arbitrary-time sampling geometry. -/
namespace Calipse

open Finset Set

noncomputable section

def exponentialSum (s : Finset ℝ) (c : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ t ∈ s, c t * Real.exp (t*x)

private def shiftedSum (s : Finset ℝ) (c : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∑ t ∈ s, c t * Real.exp ((t-a)*x)

private theorem shifted_deriv (s : Finset ℝ) (c : ℝ → ℝ) (a x : ℝ) :
    HasDerivAt (fun y => c a + shiftedSum s c a y)
      (shiftedSum s (fun t => c t * (t-a)) a x) x := by
  apply HasDerivAt.const_add
  unfold shiftedSum
  refine HasDerivAt.fun_sum fun t ht => ?_
  have h := (((hasDerivAt_id x).const_mul (t-a)).exp).const_mul (c t)
  simpa [id, mul_comm, mul_left_comm, mul_assoc] using h

private theorem scale_shift (s : Finset ℝ) (c : ℝ → ℝ) (a x : ℝ) :
    exponentialSum s c x = Real.exp (a*x) * shiftedSum s c a x := by
  unfold exponentialSum shiftedSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private theorem factor_insert (s : Finset ℝ) (c : ℝ → ℝ) {a : ℝ}
    (ha : a ∉ s) (x : ℝ) :
    exponentialSum (insert a s) c x =
      Real.exp (a*x) * (c a + shiftedSum s c a x) := by
  classical
  calc
    _ = c a * Real.exp (a*x) + exponentialSum s c x := Finset.sum_insert ha
    _ = _ := by rw [scale_shift s c a x, mul_add, mul_comm (c a)]

/-- A nonzero real exponential sum with distinct rates has fewer distinct
zeros than terms. Repeated-sign information is handled separately. -/
theorem exponential_distinct_zero_count (s : Finset ℝ) (hs : s.Nonempty)
    (c : ℝ → ℝ) (hc : ∀ t ∈ s, c t ≠ 0) {n : ℕ} (z : Fin n → ℝ)
    (hz : StrictMono z) (hzero : ∀ i, exponentialSum s c (z i) = 0) :
    n < s.card := by
  classical
  induction s using Finset.induction_on generalizing n c with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    cases n with
    | zero => exact Finset.card_pos.mpr hs
    | succ n =>
      by_cases hse : s.Nonempty
      · let f : ℝ → ℝ := fun x => c a + shiftedSum s c a x
        let derivCoeff : ℝ → ℝ := fun t => c t * (t-a)
        have hDf (x : ℝ) : HasDerivAt f (shiftedSum s derivCoeff a x) x :=
          shifted_deriv s c a x
        have hZ (i : Fin (n+1)) : f (z i) = 0 :=
          (mul_eq_zero.mp ((factor_insert s c ha _).symm.trans (hzero i))).resolve_left
            (Real.exp_pos _).ne'
        have hbetween (i : Fin n) : ∃ w, w ∈ Ioo (z i.castSucc) (z i.succ) ∧
            shiftedSum s derivCoeff a w = 0 := by
          have hi : i.castSucc < i.succ := by exact Nat.lt_succ_self _
          obtain ⟨w, hw, hw'⟩ :=
            exists_deriv_eq_zero (hz hi)
              (fun x _ => (hDf x).continuousAt.continuousWithinAt)
              ((hZ i.castSucc).trans (hZ i.succ).symm)
          exact ⟨w, hw, (hDf w).deriv.symm.trans hw'⟩
        choose w hw hW using hbetween
        have hmono : StrictMono w := by
          intro i j hij
          have hij' : i.succ ≤ j.castSucc := by exact hij
          exact (hw i).2.trans_le (hz.monotone hij') |>.trans (hw j).1
        have hW' (i : Fin n) : exponentialSum s derivCoeff (w i) = 0 := by
          rw [scale_shift s derivCoeff a (w i), hW i, mul_zero]
        have hdc : ∀ t ∈ s, derivCoeff t ≠ 0 := fun t ht =>
          mul_ne_zero (hc t (Finset.mem_insert_of_mem ht))
            (sub_ne_zero.mpr (fun e => ha (e ▸ ht)))
        rw [Finset.card_insert_of_notMem ha]
        exact Nat.succ_lt_succ (ih hse derivCoeff hdc w hmono hW')
      · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hse
        have h := hzero (0 : Fin (n+1))
        rw [he] at h hc
        have ha' := hc a (Finset.mem_insert_self _ _)
        simp [exponentialSum] at h
        exact (ha' h).elim

private theorem stationary_gap_roots {s : Finset ℝ} {a : ℝ} (ha : a ∈ s)
    (c : ℝ → ℝ) {n : ℕ} (z : Fin (n+1) → ℝ)
    (hz : StrictMono z) (hzero : ∀ i, exponentialSum s c (z i) = 0)
    (stationary : Finset (Fin (n+1)))
    (hstationary : ∀ i ∈ stationary, deriv (exponentialSum s c) (z i) = 0) :
    ∃ U : Finset ℝ, U.card = n + stationary.card ∧
      (∀ i ∈ stationary, z i ∈ U) ∧
      ∀ x ∈ U, shiftedSum (s.erase a) (fun u => c u*(u-a)) a x = 0 := by
  classical
  let t := s.erase a
  have hat : a ∉ t := Finset.notMem_erase a s
  have hst : insert a t = s := Finset.insert_erase ha
  let f : ℝ → ℝ := fun x => c a + shiftedSum t c a x
  let derivCoeff : ℝ → ℝ := fun u => c u * (u-a)
  have hfact (x : ℝ) : exponentialSum s c x = Real.exp (a*x) * f x := by
    rw [← hst]
    exact factor_insert t c hat x
  have hf (i : Fin (n+1)) : f (z i) = 0 :=
    (mul_eq_zero.mp ((hfact _).symm.trans (hzero i))).resolve_left (Real.exp_pos _).ne'
  have hDf (x : ℝ) : HasDerivAt f (shiftedSum t derivCoeff a x) x := shifted_deriv t c a x
  have hin (i : Fin n) : ∃ w, w ∈ Ioo (z i.castSucc) (z i.succ) ∧
      shiftedSum t derivCoeff a w = 0 := by
    obtain ⟨w, hw, hd⟩ := exists_deriv_eq_zero
      (hz (show i.castSucc < i.succ from Nat.lt_succ_self _))
      (fun x _ => (hDf x).continuousAt.continuousWithinAt)
      ((hf i.castSucc).trans (hf i.succ).symm)
    exact ⟨w, hw, (hDf w).deriv.symm.trans hd⟩
  choose w hw hW using hin
  have hwm : StrictMono w := by
    intro i j hij
    exact ((hw i).2.trans_le (hz.monotone (show i.succ ≤ j.castSucc from hij))).trans (hw j).1
  have hzf (i : Fin (n+1)) (hi : i ∈ stationary) : shiftedSum t derivCoeff a (z i) = 0 := by
    have hExp := ((hasDerivAt_id (z i)).const_mul a).exp
    have hDer := (hExp.mul (hDf (z i))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun x => hfact x))
    have hz' := hDer.deriv.symm.trans (hstationary i hi)
    simp only [hf i, mul_zero, zero_add, id_eq] at hz'
    exact (mul_eq_zero.mp hz').resolve_left (Real.exp_pos _).ne'
  let W := Finset.univ.image w
  let Z := stationary.image z
  have hdis : Disjoint W Z := by
    apply Finset.disjoint_left.mpr
    intro x hW' hZ'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hW'
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hZ'
    rcases le_or_gt j i.castSucc with hj | hj
    · have hl : z j ≤ z i.castSucc := hz.monotone hj
      exact (not_lt_of_ge (he.symm.trans_le hl)) (hw i).1
    · have hjs : i.succ ≤ j := hj
      have hr : z i.succ ≤ z j := hz.monotone hjs
      exact (not_lt_of_ge (hr.trans_eq he)) (hw i).2
  let U := W ∪ Z
  have hu : U.card = n + stationary.card := by
    rw [Finset.card_union_of_disjoint hdis]
    simp [W, Z, Finset.card_image_of_injective _ hwm.injective,
      Finset.card_image_of_injective _ hz.injective]
  refine ⟨U,hu,fun i hi => Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,hi,rfl⟩)), ?_⟩
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hW i
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hzf i hi

/-- A stationary zero counts twice. Rolle points in the open gaps and
stationary points at the listed zeros are disjoint. -/
theorem exponential_stationary_zero_count {s : Finset ℝ} (hs : s.Nonempty)
    (c : ℝ → ℝ) (hc : ∀ t ∈ s, c t ≠ 0) {n : ℕ} (z : Fin (n+1) → ℝ)
    (hz : StrictMono z) (hzero : ∀ i, exponentialSum s c (z i) = 0)
    (stationary : Finset (Fin (n+1)))
    (hstationary : ∀ i ∈ stationary, deriv (exponentialSum s c) (z i) = 0) :
    n + 1 + stationary.card < s.card := by
  classical
  obtain ⟨a, ha⟩ := hs
  obtain ⟨U,hu,_,hU⟩ := stationary_gap_roots ha c z hz hzero stationary hstationary
  let t := s.erase a
  let d (u : ℝ) := c u*(u-a)
  have hat : a ∉ t := Finset.notMem_erase a s
  have hst : insert a t = s := Finset.insert_erase ha
  have ht0 : t.Nonempty := by
    by_contra ht0
    have hEmpty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht0
    have hz0 := hzero 0
    rw [← hst, hEmpty] at hz0
    have hp : c a * Real.exp (a*z 0) = 0 := by simpa [exponentialSum] using hz0
    exact (hc a ha) ((mul_eq_zero.mp hp).resolve_right (Real.exp_pos _).ne')
  let e := U.orderIsoOfFin hu
  let y (i : Fin (n+stationary.card)) : ℝ := (e i : ℝ)
  have hym : StrictMono y := fun _ _ hij => e.strictMono hij
  have hy0 (i : Fin (n+stationary.card)) : exponentialSum t d (y i) = 0 := by
    rw [scale_shift, hU _ (e i).2, mul_zero]
  have hcoeff : ∀ u ∈ t, d u ≠ 0 := fun u hu =>
    mul_ne_zero (hc u (Finset.erase_subset _ _ hu)) (sub_ne_zero.mpr (fun he => hat (he ▸ hu)))
  have hb := exponential_distinct_zero_count t ht0 d hcoeff y hym hy0
  rw [← hst, Finset.card_insert_of_notMem hat]
  omega

/-- Order-independent stationary zero count for finite sets of real roots. -/
theorem exponential_finite_stationary_count {s Z T : Finset ℝ} (hs : s.Nonempty)
    {c : ℝ → ℝ} (hc : ∀ t ∈ s, c t ≠ 0) (hTZ : T ⊆ Z)
    (hZ : ∀ x ∈ Z, exponentialSum s c x = 0)
    (hT : ∀ x ∈ T, deriv (exponentialSum s c) x = 0) :
    Z.card + T.card < s.card := by
  classical
  by_cases h : Z.Nonempty
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr h).ne'
    let e := Z.orderIsoOfFin hn
    let z (i : Fin (n+1)) : ℝ := (e i : ℝ)
    let T' := Finset.univ.filter (fun i => z i ∈ T)
    have hImage : T'.image z = T := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hi).2
      · intro hx
        let i := e.symm ⟨x,hTZ hx⟩
        have hzi : z i = x := congrArg Subtype.val (e.apply_symm_apply ⟨x,hTZ hx⟩)
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzi ▸ hx⟩,hzi⟩
    have hcard : T'.card = T.card := by
      rw [← hImage, Finset.card_image_of_injective _ (fun i j he => e.injective (Subtype.ext he))]
    have hcount := exponential_stationary_zero_count hs c hc z
      (fun _ _ hij => e.strictMono hij) (fun i => hZ _ (e i).2) T'
      (fun i hi => hT _ (Finset.mem_filter.mp hi).2)
    rw [hcard] at hcount
    omega
  · have hZ' := Finset.not_nonempty_iff_eq_empty.mp h
    have hT' : T = ∅ := Finset.subset_empty.mp (hZ' ▸ hTZ)
    simp only [hZ', hT', Finset.card_empty, add_zero]
    exact Finset.card_pos.mpr hs

/-- If the finite count leaves just one slot, every prescribed stationary
zero is nondegenerate. A third order at one root would add a stationary
zero to the list of zeros of the derivative of the factored sum. -/
theorem exponential_saturated_second {s Z T : Finset ℝ} (hs : s.Nonempty)
    {c : ℝ → ℝ} (hc : ∀ t ∈ s, c t ≠ 0) (hTZ : T ⊆ Z)
    (hZ : ∀ x ∈ Z, exponentialSum s c x = 0)
    (hT : ∀ x ∈ T, deriv (exponentialSum s c) x = 0)
    (hcard : s.card = Z.card + T.card + 1) {u : ℝ} (hu : u ∈ T) :
    deriv (deriv (exponentialSum s c)) u ≠ 0 := by
  classical
  intro h₂
  have hnZ : Z.Nonempty := ⟨u,hTZ hu⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hnZ).ne'
  let e := Z.orderIsoOfFin hn
  let z (i : Fin (n+1)) : ℝ := (e i : ℝ)
  let T' := Finset.univ.filter (fun i => z i ∈ T)
  have hImage : T'.image z = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hi).2
    · intro hx
      let i := e.symm ⟨x,hTZ hx⟩
      have hzi : z i = x := congrArg Subtype.val (e.apply_symm_apply ⟨x,hTZ hx⟩)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzi ▸ hx⟩,hzi⟩
  have htc : T'.card = T.card := by
    rw [← hImage, Finset.card_image_of_injective _ (fun i j he => e.injective (Subtype.ext he))]
  obtain ⟨a,ha⟩ := hs
  obtain ⟨U,hU,hTU,hR⟩ := stationary_gap_roots ha c z
    (fun _ _ hij => e.strictMono hij) (fun i => hZ _ (e i).2) T'
    (fun i hi => hT _ (Finset.mem_filter.mp hi).2)
  have huU : u ∈ U := by
    have huI : u ∈ T'.image z := hImage.symm ▸ hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp huI
    exact hTU i hi
  let t := s.erase a
  let d (v : ℝ) := c v*(v-a)
  let D (x : ℝ) := shiftedSum t d a x
  let f (x : ℝ) := c a + shiftedSum t c a x
  let dd (v : ℝ) := d v*(v-a)
  have hat : a ∉ t := Finset.notMem_erase a s
  have hst : insert a t = s := Finset.insert_erase ha
  have htcard : s.card = t.card+1 := by rw [← hst, Finset.card_insert_of_notMem hat]
  have ht : t.Nonempty := Finset.card_pos.mp (by omega)
  have hfd (x : ℝ) : HasDerivAt f (D x) x := shifted_deriv t c a x
  have hDD (x : ℝ) : HasDerivAt D (shiftedSum t dd a x) x := by
    have h := (shifted_deriv t d a x).sub_const (d a)
    simpa only [add_sub_cancel_left] using h
  have hExp (x : ℝ) : HasDerivAt (fun y => Real.exp (a*y)) (Real.exp (a*x)*a) x := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id x).const_mul a).exp
  have hE (x : ℝ) : exponentialSum s c x = Real.exp (a*x)*f x := by
    rw [← hst]
    exact factor_insert t c hat x
  have hFu : f u = 0 :=
    (mul_eq_zero.mp ((hE u).symm.trans (hZ u (hTZ hu)))).resolve_left (Real.exp_pos _).ne'
  have huD : D u = 0 := hR _ huU
  have hdE : deriv (exponentialSum s c) =
      fun x => Real.exp (a*x)*(a*f x + D x) := by
    funext x
    have hh := ((hExp x).mul (hfd x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hE)
    rw [hh.deriv]
    ring
  have hDDu : shiftedSum t dd a u = 0 := by
    rw [hdE] at h₂
    have hh := (hExp u).mul (((hfd u).const_mul a).add (hDD u))
    change deriv ((fun y => Real.exp (a*y)) * ((fun y => a*f y) + D)) u = 0 at h₂
    rw [hh.deriv] at h₂
    simp only [Pi.add_apply, hFu, huD, mul_zero, zero_add] at h₂
    exact (mul_eq_zero.mp h₂).resolve_left (Real.exp_pos _).ne'
  have htd : ∀ v ∈ t, d v ≠ 0 := fun v hv =>
    mul_ne_zero (hc v (Finset.erase_subset _ _ hv)) (sub_ne_zero.mpr (fun he => hat (he ▸ hv)))
  have hUZ (x : ℝ) (hx : x ∈ U) : exponentialSum t d x = 0 := by
    rw [scale_shift t d a x, show shiftedSum t d a x = 0 from hR x hx, mul_zero]
  have hu' : deriv (exponentialSum t d) u = 0 := by
    have hh := ((hExp u).mul (hDD u)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (scale_shift t d a))
    rw [hh.deriv, huD, hDDu]
    ring
  have hbad := exponential_finite_stationary_count ht htd
    (Z := U) (T := {u}) (Finset.singleton_subset_iff.mpr huU) hUZ (by simpa using hu')
  rw [Finset.card_singleton] at hbad
  omega

#print axioms exponential_stationary_zero_count

/-- Vanishing at as many distinct points as available exponents forces all
coefficients to be zero, including when some terms are initially zero. -/
theorem exponential_coefficients_zero {s : Finset ℝ} (c : ℝ → ℝ)
    {n : ℕ} (hcard : s.card ≤ n) (z : Fin n → ℝ) (hz : StrictMono z)
    (hzero : ∀ i, exponentialSum s c (z i) = 0) : ∀ a ∈ s, c a = 0 := by
  classical
  intro a ha
  by_contra hc
  let t := s.filter (fun x => c x ≠ 0)
  have he : t.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha,hc⟩⟩
  have ht (x : ℝ) : exponentialSum t c x = exponentialSum s c x := by
    unfold exponentialSum
    apply Finset.sum_filter_of_ne
    intro b hb hterm
    exact fun hcz => hterm (by simp [hcz])
  have hcount := exponential_distinct_zero_count t he c
    (fun b hb => (Finset.mem_filter.mp hb).2) z hz (fun i => (ht _).trans (hzero i))
  exact (not_lt_of_ge ((Finset.card_filter_le _ _).trans hcard)) hcount

/-- A signed difference of finite relaxation spectra in rate coordinates.
An instantaneous jump contributes its mass at positive observation times. -/
def signedStep (s : Finset ℝ) (c : ℝ → ℝ) (jump t : ℝ) : ℝ :=
  jump + ∑ a ∈ s, c a * (1-Real.exp (a*t))

/-- Arbitrary positive times identify the visible signed difference when
the union of supports has size at most the number of readings. A jump uses
one slot; an invisible zero-rate mode is excluded from this visible support. -/
theorem arbitrary_visible_weights_unique {s : Finset ℝ} (c : ℝ → ℝ) (jump : ℝ)
    (hneg : ∀ a ∈ s, a < 0) {n : ℕ} (times : Fin n → ℝ) (ht : StrictMono times)
    (htpos : ∀ i, 0 < times i)
    (hcard : s.card + (if jump = 0 then 0 else 1) ≤ n)
    (hmatch : ∀ i, signedStep s c jump (times i) = 0) :
    jump = 0 ∧ ∀ a ∈ s, c a = 0 := by
  classical
  have hn : (0 : ℝ) ∉ s := fun h => (lt_irrefl 0) (hneg 0 h)
  let d (a : ℝ) := if a = 0 then jump + ∑ b ∈ s, c b else -c a
  have hf (t : ℝ) : exponentialSum (insert 0 s) d t = signedStep s c jump t := by
    unfold exponentialSum signedStep
    rw [Finset.sum_insert hn]
    simp only [d, if_pos rfl, zero_mul, Real.exp_zero, mul_one]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [if_neg (hneg a ha).ne]
    ring
  have hcoeff : ∀ a ∈ insert (0 : ℝ) s, d a = 0 := by
    by_cases hj : jump = 0
    · let allTimes : Fin (n+1) → ℝ := Fin.cons (0 : ℝ) times
      have hmono : StrictMono allTimes := by
        intro i j hij
        revert hij
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · exact fun hij => (lt_irrefl (0 : Fin (n+1)) hij).elim
          · exact fun _ => htpos j'
        · refine Fin.cases ?_ (fun j' => ?_) j
          · exact fun hij => (Nat.not_lt_zero _ hij).elim
          · exact fun hij => ht (Fin.succ_lt_succ_iff.mp hij)
      refine exponential_coefficients_zero d ?_ allTimes hmono ?_
      · simpa [Finset.card_insert_of_notMem hn, hj] using Nat.succ_le_succ hcard
      · intro i
        rw [hf]
        refine Fin.cases ?_ (fun j => hmatch j) i
        simp [allTimes, signedStep, hj]
    · refine exponential_coefficients_zero d ?_ times ht (fun i => (hf _).trans (hmatch i))
      rw [Finset.card_insert_of_notMem hn]
      simpa [hj] using hcard
  have hcs (a : ℝ) (ha : a ∈ s) : c a = 0 := by
    simpa [d, (hneg a ha).ne] using hcoeff a (Finset.mem_insert_of_mem ha)
  have hj := hcoeff 0 (Finset.mem_insert_self _ _)
  have hs : ∑ b ∈ s, c b = 0 := Finset.sum_eq_zero hcs
  exact ⟨by simpa [d, hs] using hj, hcs⟩

/-- The nonnegative supporting function has double zeros at the listed
strictly interior log-coordinates. Zero coefficients consume no slots. -/
theorem nonnegative_exponential_interior_roots {s : Finset ℝ} (c : ℝ → ℝ)
    (hnz : ∃ t ∈ s, c t ≠ 0) {n : ℕ} (z : Fin n → ℝ) (hz : StrictMono z)
    (hleft : ∀ i, z i < 0)
    (hnonneg : ∀ x < 0, 0 ≤ exponentialSum s c x)
    (hzero : ∀ i, exponentialSum s c (z i) = 0) :
    2*n < (s.filter (fun t => c t ≠ 0)).card := by
  classical
  let t := s.filter (fun t => c t ≠ 0)
  obtain ⟨a,ha,hc⟩ := hnz
  have ht : t.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha,hc⟩⟩
  have he (x : ℝ) : exponentialSum t c x = exponentialSum s c x := by
    unfold exponentialSum
    apply Finset.sum_filter_of_ne
    intro b hb hterm
    exact fun hcz => hterm (by simp [hcz])
  cases n with
  | zero => simpa only [mul_zero] using Finset.card_pos.mpr ht
  | succ n =>
    have hlocal (i : Fin (n+1)) : IsLocalMin (exponentialSum t c) (z i) := by
      have hh := Iio_mem_nhds (hleft i)
      filter_upwards [hh] with y hy
      rw [he, he, hzero i]
      exact hnonneg y hy
    have hcount := exponential_stationary_zero_count ht c
      (fun a ha => (Finset.mem_filter.mp ha).2) z hz
      (fun i => (he _).trans (hzero i)) Finset.univ
      (fun i _ => (hlocal i).deriv_eq_zero)
    simpa [two_mul] using hcount

#print axioms nonnegative_exponential_interior_roots

#print axioms arbitrary_visible_weights_unique

#print axioms exponential_distinct_zero_count

end
end Calipse
