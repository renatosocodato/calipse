import CalipseExponential
import CalipseMomentHull
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Set.Infinite

/-! The arbitrary-time power curve and finite level sets of affine probes. -/
namespace Calipse

open Set MeasureTheory

noncomputable section

def samplingCurve {d : ℕ} (times : Fin d → ℝ)
    (x : Icc (0 : ℝ) 1) : Fin d → ℝ :=
  fun i => (x : ℝ) ^ times i

theorem continuous_sampling_curve {d : ℕ} (times : Fin d → ℝ)
    (ht : ∀ i, 0 < times i) : Continuous (samplingCurve times) := by
  apply continuous_pi
  intro i
  exact (Real.continuous_rpow_const (by linarith [ht i])).comp continuous_subtype_val

private theorem lin_probe_eq {d : ℕ} (l : StrongDual ℝ (Fin d → ℝ)) (y : Fin d → ℝ) :
    l y = ∑ i, l (Pi.single i (1 : ℝ)) * y i := by
  classical
  have he : (∑ i, y i • (Pi.single i (1 : ℝ) : Fin d → ℝ)) = y := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [← he, map_sum]
  simp [map_smul, mul_comm]

theorem finite_sampling_level {d : ℕ} (times : Fin d → ℝ)
    (hm : StrictMono times) (ht : ∀ i, 0 < times i)
    (l : StrongDual ℝ (Fin d → ℝ)) (hl : l ≠ 0) (u : ℝ) :
    {x : Icc (0 : ℝ) 1 | l (samplingCurve times x) = u}.Finite := by
  classical
  let c (i : Fin d) := l (Pi.single i (1:ℝ))
  have hh : ∃ i, c i ≠ 0 := by
    by_contra! h
    apply hl
    ext y
    rw [lin_probe_eq]
    change (∑ i, c i * y i) = 0
    simp [h]
  obtain ⟨i₀, hi₀⟩ := hh
  haveI : Nonempty (Fin d) := ⟨i₀⟩
  let rates := Finset.univ.image times
  let s := insert (0 : ℝ) rates
  have h0 : (0 : ℝ) ∉ rates := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact (ht i).ne' hi
  let a (t : ℝ) := if t = 0 then -u else c (Function.invFun times t)
  have han (i : Fin d) : a (times i) = c i := by
    simp [a, (ht i).ne', Function.leftInverse_invFun hm.injective i]
  let R := {x : Icc (0 : ℝ) 1 | l (samplingCurve times x) = u ∧ 0 < (x : ℝ)}
  have hR : R.Finite := by
    by_contra hInf
    have hInf' : R.Infinite := hInf
    letI : Infinite R := hInf'.to_subtype
    obtain ⟨Z,hcard⟩ := Finset.exists_card_eq (α := R) s.card
    let e := Z.orderIsoOfFin hcard
    let w (i : Fin s.card) : ℝ := ((e i : R) : Icc (0 : ℝ) 1)
    let z (i : Fin s.card) : ℝ := Real.log (w i)
    have hpos (i : Fin s.card) : 0 < w i := ((e i : R).2).2
    have hmz : StrictMono z := fun i j hij =>
      Real.strictMonoOn_log (hpos i) (hpos j) (e.strictMono hij)
    have hzero (i : Fin s.card) : exponentialSum s a (z i) = 0 := by
      have hw : l (samplingCurve times (e i : R)) = u := ((e i : R).2).1
      rw [lin_probe_eq] at hw
      unfold exponentialSum s
      rw [Finset.sum_insert h0]
      simp only [show a 0 = -u by simp [a], zero_mul, Real.exp_zero, mul_one]
      unfold rates
      rw [Finset.sum_image (fun _ _ _ _ h => hm.injective h)]
      simp_rw [han]
      have he (j : Fin d) : Real.exp (times j * z i) = (w i)^(times j) := by
        rw [Real.rpow_def_of_pos (hpos i)]
        change Real.exp (times j * Real.log (w i)) = _
        rw [mul_comm (times j)]
      simp_rw [he]
      change -u + (∑ j, l (Pi.single j (1 : ℝ)) * samplingCurve times (e i : R) j) = 0
      rw [hw, neg_add_cancel]
    have hc := exponential_coefficients_zero a le_rfl z hmz hzero
    have hmem : times i₀ ∈ s := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩)
    exact hi₀ ((han i₀).symm.trans (hc _ hmem))
  refine (hR.union (finite_singleton (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1))).subset ?_
  intro x hx
  by_cases hp : 0 < (x : ℝ)
  · exact Or.inl ⟨hx, hp⟩
  · exact Or.inr (mem_singleton_iff.mpr (Subtype.ext (le_antisymm (le_of_not_gt hp) x.2.1)))

/-- A nonzero nonnegative supporting probe has at most `n` roots below
the right endpoint, with a left-endpoint root consuming a slot. -/
theorem sampling_support_card {n : ℕ} (times : Fin (2*n) → ℝ)
    (htm : StrictMono times) (ht : ∀ i, 0 < times i)
    (l : StrongDual ℝ (Fin (2*n) → ℝ)) (hl : l ≠ 0) (u : ℝ)
    (hle : ∀ x, l (samplingCurve times x) ≤ u)
    {ι : Type} [Fintype ι] (node : ι → Icc (0 : ℝ) 1) (hinj : Function.Injective node)
    (hright : ∀ i, (node i : ℝ) < 1)
    (hz : ∀ i, l (samplingCurve times (node i)) = u) :
    Fintype.card ι ≤ n := by
  classical
  let c (i : Fin (2*n)) := -l (Pi.single i (1 : ℝ))
  have hnonzero : ∃ i, c i ≠ 0 := by
    by_contra! h
    apply hl
    ext y
    rw [lin_probe_eq]
    have hc (i : Fin (2*n)) : l (Pi.single i (1 : ℝ)) = 0 := neg_eq_zero.mp (h i)
    simp [hc]
  obtain ⟨i₀, hi₀⟩ := hnonzero
  letI : Nonempty (Fin (2*n)) := ⟨i₀⟩
  let rates := Finset.univ.image times
  let s := insert (0 : ℝ) rates
  have h0 : (0 : ℝ) ∉ rates := by
    rintro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact (ht i).ne' hi
  let a (t : ℝ) := if t = 0 then u else c (Function.invFun times t)
  have han (i : Fin (2*n)) : a (times i) = c i := by
    simp [a, (ht i).ne', Function.leftInverse_invFun htm.injective i]
  have hterm : ∃ t ∈ s, a t ≠ 0 := ⟨times i₀, Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _,rfl⟩), (han i₀).symm ▸ hi₀⟩
  have hsc : s.card = 2*n+1 := by
    rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injective _ htm.injective]
    simp
  have hsum (x : Icc (0 : ℝ) 1) (hp : 0 < (x : ℝ)) :
      exponentialSum s a (Real.log (x : ℝ)) = u - l (samplingCurve times x) := by
    rw [lin_probe_eq]
    unfold exponentialSum s
    rw [Finset.sum_insert h0]
    simp only [show a 0 = u by simp [a], zero_mul, Real.exp_zero, mul_one]
    unfold rates
    rw [Finset.sum_image (fun _ _ _ _ h => htm.injective h)]
    simp_rw [han, c, neg_mul, Finset.sum_neg_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [samplingCurve, Real.rpow_def_of_pos hp, mul_comm (times i)]
  have hn (t : ℝ) (ht' : t < 0) : 0 ≤ exponentialSum s a t := by
    let x : Icc (0 : ℝ) 1 :=
      ⟨Real.exp t, (Real.exp_pos _).le, (Real.exp_le_one_iff.mpr ht'.le)⟩
    have hh := hsum x (Real.exp_pos _)
    change exponentialSum s a (Real.log (Real.exp t)) = _ at hh
    rw [Real.log_exp] at hh
    rw [hh]
    exact sub_nonneg.mpr (hle x)
  let pos := (Finset.univ : Finset ι).filter (fun i => 0 < (node i : ℝ))
  let zero := (Finset.univ : Finset ι).filter (fun i => ¬0 < (node i : ℝ))
  let w (i : ι) := Real.log (node i : ℝ)
  have hwi : Set.InjOn w pos := by
    intro i hi j hj he
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    exact hinj (Subtype.ext (Real.strictMonoOn_log.injOn hi' hj' he))
  let S := pos.image w
  have hS : S.card = pos.card := Finset.card_image_of_injOn hwi
  let e := S.orderIsoOfFin hS
  have hinfo (i : Fin pos.card) : ∃ j : ι, 0 < (node j : ℝ) ∧ w j = (e i : ℝ) := by
    obtain ⟨j,hj,hje⟩ := Finset.mem_image.mp (e i).property
    exact ⟨j,(Finset.mem_filter.mp hj).2,hje⟩
  have hleft (i : Fin pos.card) : (e i : ℝ) < 0 := by
    obtain ⟨j,hj,he⟩ := hinfo i
    rw [← he]
    exact Real.log_neg hj (hright j)
  have hzero (i : Fin pos.card) : exponentialSum s a (e i : ℝ) = 0 := by
    obtain ⟨j,hj,he⟩ := hinfo i
    rw [← he, hsum _ hj, hz j, sub_self]
  have hcnt := nonnegative_exponential_interior_roots a hterm
    (fun i => (e i : ℝ)) (fun _ _ hij => e.strictMono hij) hleft hn hzero
  have htc : pos.card + zero.card = Fintype.card ι := by
    simpa [pos, zero] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (fun i => 0 < (node i : ℝ))
  by_cases hJ : zero.Nonempty
  · obtain ⟨j,hj⟩ := hJ
    have hx (i : ι) (hi : i ∈ zero) : (node i : ℝ) = 0 :=
      le_antisymm (le_of_not_gt (Finset.mem_filter.mp hi).2) (node i).2.1
    have ha0 : a 0 = 0 := by
      have hh := hz j
      have hv : samplingCurve times (node j) = 0 := by
        ext k
        simp [samplingCurve, hx j hj, Real.zero_rpow (ht k).ne']
      rw [hv, map_zero] at hh
      simp [a, ← hh]
    have hZc : zero.card ≤ 1 := Finset.card_le_one.mpr (fun i hi j hj =>
      hinj (Subtype.ext ((hx i hi).trans (hx j hj).symm)))
    have hh : (s.filter (fun t => a t ≠ 0)).card ≤ 2*n := by
      have hsub : s.filter (fun t => a t ≠ 0) ⊆ rates := by
        intro t ht'
        obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp ht'
        rcases Finset.mem_insert.mp hmem with he | he
        · exact (hne (he ▸ ha0)).elim
        · exact he
      simpa [rates, Finset.card_image_of_injective _ htm.injective] using Finset.card_le_card hsub
    omega
  · have hJ' : zero.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hJ)
    have hh := Finset.card_filter_le s (fun t => a t ≠ 0)
    omega

/-- The absolute step means at arbitrary positive times match a finite
rival whose total visible mass is strictly below one. This construction
admits a left-endpoint jump when the closed rival class permits it. -/
theorem arbitrary_times_closed_rival {n : ℕ} (hn : 0 < n) (times : Fin (2*n) → ℝ)
    (htm : StrictMono times) (ht : ∀ i, 0 < times i)
    (μ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ] (hs : μ.support.Infinite) :
    ∃ (ι : Type) (inst : Fintype ι) (w : ι → ℝ) (x : ι → Icc (0 : ℝ) 1),
      @Fintype.card ι inst ≤ n ∧ Function.Injective x ∧
      (∀ i, 0 < w i) ∧ (∀ i, (x i : ℝ) < 1) ∧
      (∑ i, w i) ∈ Ioo (0 : ℝ) 1 ∧
      ∀ j, (∫ t, (1 - (t : ℝ)^(times j)) ∂μ) =
        ∑ i, w i * (1-(x i : ℝ)^(times j)) := by
  classical
  let X := Icc (0 : ℝ) 1
  letI : Infinite X := Set.Icc.infinite (by norm_num : (0 : ℝ) < 1)
  let f := samplingCurve times
  let K := convexHull ℝ (range f)
  let m := ∫ x, f x ∂μ
  let one : X := ⟨1, by norm_num [X]⟩
  have hc := continuous_sampling_curve times ht
  have hf := finite_sampling_level times htm ht
  have hinit := curve_hull_interior_nonempty f hf
  have hm := curve_barycenter_interior f hc μ hs hinit hf
  have hne : m ≠ f one := by
    let j : Fin (2*n) := ⟨0, by omega⟩
    let l : StrongDual ℝ (Fin (2*n) → ℝ) := ContinuousLinearMap.proj j
    have hl : l ≠ 0 := by
      intro hz
      have hh := DFunLike.congr_fun hz (fun _ => (1 : ℝ))
      change (1 : ℝ) = 0 at hh
      norm_num at hh
    have hupper : ∀ y ∈ K, l y ≤ 1 := by
      have hHull : K ⊆ l ⁻¹' Iic (1 : ℝ) :=
        convexHull_min (by rintro _ ⟨x,rfl⟩; exact Real.rpow_le_one x.2.1 x.2.2 (ht j).le)
          ((convex_Iic (1 : ℝ)).linear_preimage l.toLinearMap)
      exact fun _ hy => hHull hy
    intro he
    have hS := strict_support_on_interior hm hl hupper
    change l m < 1 at hS
    rw [he] at hS
    change (1 : ℝ) ^ times j < 1 at hS
    simp at hS
  obtain ⟨r, hr, q, hq, hdecomp⟩ :=
    compact_endpoint_decomposition (compact_curve_hull f hc) hm hne
  obtain ⟨l, hl, ι, inst, w, x, hle, hinj, hw, hmass, hrep, hexposed⟩ :=
    curve_frontier_atoms f hc hq hinit
  letI := inst
  have hmax : ∀ y ∈ K, l y ≤ l q := by
    have hHull : K ⊆ l ⁻¹' Iic (l q) :=
      convexHull_min (by rintro _ ⟨x,rfl⟩; exact hle x)
        ((convex_Iic (l q)).linear_preimage l.toLinearMap)
    exact fun _ hy => hHull hy
  have hp := removed_endpoint_off_face hm hl hmax hr.1 hdecomp
  have hright (i : ι) : (x i : ℝ) < 1 := by
    refine lt_of_le_of_ne (x i).2.2 fun he => ?_
    have he' : x i = one := Subtype.ext he
    exact hp.ne (he' ▸ hexposed i)
  have hcnt := sampling_support_card times htm ht l hl (l q) hle x hinj hright hexposed
  have hwMass : (∑ i, (1-r)*w i) = 1-r := by
    rw [← Finset.mul_sum, hmass, mul_one]
  refine ⟨ι, inst, fun i => (1-r)*w i, x, hcnt, hinj,
    fun i => mul_pos (sub_pos.mpr hr.2) (hw i), hright, ?_, ?_⟩
  · rw [hwMass]
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  intro j
  have hj := congrFun hdecomp j
  have hF : Integrable f μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let coord : StrongDual ℝ (Fin (2*n) → ℝ) := ContinuousLinearMap.proj j
  have hstep : m j = ∫ t, (t : ℝ) ^ times j ∂μ := by
    change (∫ t, f t ∂μ) j = _
    exact (coord.integral_comp_comm hF).symm
  have hval : f one j = 1 := Real.one_rpow _
  have hx : q j = ∑ i, w i * (x i : ℝ) ^ times j := by
    rw [← hrep]
    simp [Finset.sum_apply, f, samplingCurve, Pi.smul_apply, smul_eq_mul]
  have hi : Integrable (fun t : X => (t : ℝ) ^ times j) μ :=
    coord.integrable_comp hF
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    ← hstep]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
  rw [hval, hx, mul_one, Finset.mul_sum] at hj
  simp_rw [← mul_assoc] at hj
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [hwMass]
  linarith

#print axioms arbitrary_times_closed_rival

#print axioms sampling_support_card

#print axioms finite_sampling_level

end
end Calipse
