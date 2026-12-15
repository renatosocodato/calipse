import CalipseArbitraryCurve
import CalipseProbeSign
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A nonnegative generalized polynomial vanishes at the endpoint and any
prescribed interior nodes when there are fewer than n of those nodes. -/
namespace Calipse

open Finset Set MeasureTheory

noncomputable section

private def probe (a c : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ i, c i * Real.exp (a i*x)

private def probeSlope (a c : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ i, c i * (Real.exp (a i*x) * a i)

private theorem probe_hasDerivAt (a c : Fin k → ℝ) (x : ℝ) :
    HasDerivAt (probe a c) (probeSlope a c x) x := by
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [id_eq,mul_one] using
    (((hasDerivAt_id x).const_mul (a i)).exp).const_mul (c i)

private def probeConstraints (a : Fin k → ℝ) (S T : Finset ℝ) :
    (Fin k → ℝ) →ₗ[ℝ] ((S → ℝ) × (T → ℝ)) where
  toFun c := (fun x => probe a c x, fun x => probeSlope a c x)
  map_add' c d := by
    ext x
    · simp [probe, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    · simp [probeSlope, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' t c := by
    ext x
    · simp [probe, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    · simp [probeSlope, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem find_probe {k : ℕ} (a : Fin k → ℝ) (S T : Finset ℝ)
    (h : S.card + T.card < k) :
    ∃ c : Fin k → ℝ, c ≠ 0 ∧ (∀ x ∈ S, probe a c x = 0) ∧
      ∀ x ∈ T, deriv (probe a c) x = 0 := by
  let L := probeConstraints a S T
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_prod] using h)
  obtain ⟨c,hc,hne⟩ := (LinearMap.ker L).ne_bot_iff.mp hk
  have hL : L c = 0 := LinearMap.mem_ker.mp hc
  refine ⟨c,hne,fun x hx => ?_,fun x hx => ?_⟩
  · exact congrFun (congrArg Prod.fst hL) ⟨x,hx⟩
  · rw [(probe_hasDerivAt a c x).deriv]
    exact congrFun (congrArg Prod.snd hL) ⟨x,hx⟩

private theorem padded_nodes (T : Finset ℝ) (hT : ∀ x ∈ T, x < 0)
    (hcard : T.card ≤ n) :
    ∃ U : Finset ℝ, T ⊆ U ∧ U.card = n ∧ ∀ x ∈ U, x < 0 := by
  classical
  have hInf : (Iio (0 : ℝ) \ (T : Set ℝ)).Infinite :=
    (Set.Iio_infinite (0 : ℝ)).sdiff T.finite_toSet
  obtain ⟨V,hV,hcardV⟩ := hInf.exists_subset_card_eq (n-T.card)
  have hdis : Disjoint T V := Finset.disjoint_left.mpr fun x hx hxV => (hV hxV).2 hx
  refine ⟨T ∪ V,fun x hx => Finset.mem_union.mpr (Or.inl hx),?_,?_⟩
  · rw [Finset.card_union_of_disjoint hdis,hcardV]
    omega
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hT x hx
    · exact (hV hx).1

/-- Finite interpolation with `n` prescribed double roots and a root at
zero. Saturation of the zero count controls all remaining real roots. -/
theorem one_sign_interpolation (a : Fin (2*n+2) → ℝ) (ha : StrictMono a)
    (T : Finset ℝ) (hT : ∀ x ∈ T, x < 0) (hcard : T.card ≤ n) :
    ∃ c : Fin (2*n+2) → ℝ, c ≠ 0 ∧ probe a c 0 = 0 ∧
      (∀ x ∈ T, probe a c x = 0) ∧ (∀ x < 0, 0 ≤ probe a c x) ∧
      {x : ℝ | x < 0 ∧ probe a c x = 0}.Finite := by
  classical
  obtain ⟨U,hTU,hUc,hU⟩ := padded_nodes T hT hcard
  let Z := insert (0 : ℝ) U
  have h0 : 0 ∉ U := fun hz => (lt_irrefl 0) (hU 0 hz)
  have hZc : Z.card = n+1 := by rw [Finset.card_insert_of_notMem h0,hUc]
  obtain ⟨c,hc,hZ,hstat⟩ := find_probe a Z U (by omega)
  let s := (Finset.univ : Finset (Fin (2*n+2))).image a
  let d (x : ℝ) := c (Function.invFun a x)
  have hda (i : Fin (2*n+2)) : d (a i) = c i := by
    simp [d, Function.leftInverse_invFun ha.injective i]
  have he : exponentialSum s d = probe a c := by
    funext x
    unfold exponentialSum s
    rw [Finset.sum_image (fun _ _ _ _ hx => ha.injective hx)]
    simp_rw [hda]
    rfl
  have hsc : s.card = 2*n+2 := by simp [s, Finset.card_image_of_injective _ ha.injective]
  let S := s.filter (fun t => d t ≠ 0)
  have hS : S.Nonempty := by
    by_contra h
    apply hc
    ext i
    have hm : a i ∈ s := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    by_contra hci
    exact h ⟨a i,Finset.mem_filter.mpr ⟨hm,by simpa only [hda,Pi.zero_apply] using hci⟩⟩
  have hred : exponentialSum S d = probe a c := by
    rw [← he]
    funext x
    unfold exponentialSum
    apply Finset.sum_filter_of_ne
    intro b hb hterm
    exact fun hcz => hterm (by simp [hcz])
  have hUsub : U ⊆ Z := fun x hx => Finset.mem_insert_of_mem hx
  have hdc : ∀ t ∈ S, d t ≠ 0 := fun t ht => (Finset.mem_filter.mp ht).2
  have hZ' (x : ℝ) (hx : x ∈ Z) : exponentialSum S d x = 0 := by rw [hred,hZ x hx]
  have hU' (x : ℝ) (hx : x ∈ U) : deriv (exponentialSum S d) x = 0 := by
    rw [hred,hstat x hx]
  have hh := exponential_finite_stationary_count hS hdc hUsub hZ' hU'
  have hUpper : S.card ≤ s.card := Finset.card_filter_le _ _
  have hSat : S.card = Z.card + U.card + 1 := by omega
  have hzeros (x : ℝ) (hx : probe a c x = 0) : x ∈ Z := by
    by_contra hxZ
    have hZnew (y : ℝ) (hy : y ∈ insert x Z) : exponentialSum S d y = 0 := by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rwa [hred]
      · exact hZ' _ hy
    have hh := exponential_finite_stationary_count hS hdc
      (fun y hy => Finset.mem_insert_of_mem (hUsub hy)) hZnew hU'
    rw [Finset.card_insert_of_notMem hxZ] at hh
    omega
  have hfinite : {x : ℝ | x < 0 ∧ probe a c x = 0}.Finite :=
    Z.finite_toSet.subset fun x hx => hzeros _ hx.2
  have hzero_in_U (x : ℝ) (hx : x < 0) (h : probe a c x = 0) : x ∈ U :=
    (Finset.mem_insert.mp (hzeros x h)).resolve_left hx.ne
  rcases finite_stationary_nonzero_second_keep_sign (probe a c)
    (continuous_iff_continuousAt.mpr fun x => (probe_hasDerivAt a c x).continuousAt)
    hfinite (fun x hx h => hstat _ (hzero_in_U x hx h))
    (fun x hx h => by
      rw [← hred]
      exact exponential_saturated_second hS hdc hUsub hZ' hU' hSat (hzero_in_U x hx h))
    with hpos | hneg
  · exact ⟨c,hc,hZ _ (Finset.mem_insert_self _ _),fun x hx => hZ _ (hUsub (hTU hx)),hpos,hfinite⟩
  · have hprobe (x : ℝ) : probe a (-c) x = -probe a c x := by
      simp [probe, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    refine ⟨-c,neg_ne_zero.mpr hc,?_,?_,?_,?_⟩
    · rw [hprobe,hZ _ (Finset.mem_insert_self _ _),neg_zero]
    · intro x hx
      rw [hprobe,hZ _ (hUsub (hTU hx)),neg_zero]
    · intro x hx
      rw [hprobe]
      exact neg_nonneg.mpr (hneg x hx)
    · exact hfinite.subset fun x hx => ⟨hx.1, neg_eq_zero.mp ((hprobe x).symm.trans hx.2)⟩

/-- Precisely n positive-rate interior modes match the absolute readings
at 2n arbitrary distinct positive times, with total plateau below that
of the infinite-support target. -/
theorem arbitrary_times_interior_rival (times : Fin (2*n+2) → ℝ)
    (htm : StrictMono times) (ht : ∀ i, 0 < times i)
    (μ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ] (hs : μ.support.Infinite) :
    ∃ (ι : Type) (inst : Fintype ι) (w : ι → ℝ) (x : ι → Icc (0 : ℝ) 1),
      @Fintype.card ι inst = n+1 ∧ Function.Injective x ∧
      (∀ i, 0 < w i) ∧ (∀ i, (x i : ℝ) ∈ Ioo (0 : ℝ) 1) ∧
      (∑ i, w i) ∈ Ioo (0 : ℝ) 1 ∧
      ∀ j, (∫ t, (1 - (t : ℝ)^(times j)) ∂μ) =
        ∑ i, w i * (1-(x i : ℝ)^(times j)) := by
  classical
  have heq : 2*(n+1) = 2*n+2 := by omega
  let a : Fin (2*(n+1)) → ℝ := times ∘ Fin.cast heq
  have hma : StrictMono a := fun _ _ h => htm h
  have hpa (i : Fin (2*(n+1))) : 0 < a i := ht _
  obtain ⟨ι,inst,w,x,hcard,hinj,hw,hright,hmass,hstep⟩ :=
    arbitrary_times_closed_rival (Nat.succ_pos n) a hma hpa μ hs
  letI := inst
  have hstep' (j : Fin (2*n+2)) :
      (∫ t, (1-(t : ℝ)^times j) ∂μ) = ∑ i, w i * (1-(x i : ℝ)^times j) := by
    simpa [a] using hstep (Fin.cast heq.symm j)
  let pos := (Finset.univ : Finset ι).filter (fun i => 0 < (x i : ℝ))
  have hfull : pos.card = n+1 := by
    by_contra hb
    have hc : pos.card ≤ n := by
      have hh := Finset.card_filter_le (Finset.univ : Finset ι) (fun i => 0 < (x i : ℝ))
      rw [Finset.card_univ] at hh
      change pos.card ≤ Fintype.card ι at hh
      change Fintype.card ι ≤ n+1 at hcard
      omega
    let T := pos.image (fun i => Real.log (x i : ℝ))
    have hTc : T.card ≤ n := Finset.card_image_le.trans hc
    have hT (t : ℝ) (ht' : t ∈ T) : t < 0 := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht'
      exact Real.log_neg (Finset.mem_filter.mp hi).2 (hright i)
    obtain ⟨c,hc0,hcSum,hcNodes,hcPos,hcZeros⟩ := one_sign_interpolation times htm T hT hTc
    let g (t : Icc (0 : ℝ) 1) : ℝ := ∑ j, c j * (t : ℝ)^times j
    have hcont : Continuous g := by
      apply continuous_finsetSum
      intro j _
      exact continuous_const.mul (continuous_apply j |>.comp (continuous_sampling_curve times ht))
    have hmap (t : Icc (0 : ℝ) 1) (hp : 0 < (t : ℝ)) :
        g t = probe times c (Real.log (t : ℝ)) := by
      unfold g probe
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.rpow_def_of_pos hp, mul_comm (Real.log (t : ℝ))]
    have hOne : ∑ j, c j = 0 := by simpa [probe] using hcSum
    have h0 (t : Icc (0 : ℝ) 1) (hp : (t : ℝ) = 0) : g t = 0 := by
      unfold g
      simp [hp, Real.zero_rpow (ht _).ne']
    have h1 (t : Icc (0 : ℝ) 1) (hp : (t : ℝ) = 1) : g t = 0 := by
      simpa [g,hp] using hOne
    have hn (t : Icc (0 : ℝ) 1) : 0 ≤ g t := by
      rcases lt_or_eq_of_le t.2.1 with hpos | hzero
      · rcases lt_or_eq_of_le t.2.2 with hlt | h1t
        · rw [hmap t hpos]
          exact hcPos _ (Real.log_neg hpos hlt)
        · rw [h1 t h1t]
      · rw [h0 t hzero.symm]
    have hNodes (i : ι) : g (x i) = 0 := by
      by_cases hi : 0 < (x i : ℝ)
      · rw [hmap _ hi]
        exact hcNodes _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)
      · exact h0 _ (le_antisymm (le_of_not_gt hi) (x i).2.1)
    have hFin : {t : Icc (0 : ℝ) 1 | g t = 0}.Finite := by
      apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
      apply ((hcZeros.image Real.exp).union ({0,1} : Set ℝ).toFinite).subset
      rintro y ⟨t,ht',rfl⟩
      rcases lt_or_eq_of_le t.2.1 with hp | h0t
      · rcases lt_or_eq_of_le t.2.2 with hx | h1t
        · refine Or.inl ⟨Real.log (t : ℝ),⟨Real.log_neg hp hx,?_⟩,Real.exp_log hp⟩
          rw [← hmap t hp]
          exact ht'
        · exact Or.inr (by simp [h1t])
      · exact Or.inr (by simp [← h0t])
    have hg : Integrable g μ := hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    obtain ⟨t,ht',htg⟩ := hs.exists_notMem_finite hFin
    have hp : 0 < ∫ t, g t ∂μ := by
      apply (integral_pos_iff_support_of_nonneg hn hg).mpr
      exact (Measure.mem_support_iff_forall t).mp ht' _ <|
        (isOpen_ne_fun hcont continuous_const).mem_nhds htg
    have hstepInt (j : Fin (2*n+2)) :
        Integrable (fun t : Icc (0 : ℝ) 1 => 1-(t : ℝ)^times j) μ :=
      (continuous_const.sub ((continuous_apply j).comp
        (continuous_sampling_curve times ht))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have he (t : Icc (0 : ℝ) 1) : -g t = ∑ j, c j*(1-(t : ℝ)^times j) := by
      simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,hOne,zero_sub]
      rfl
    have hInt : (∫ t, -g t ∂μ) = ∑ i, w i * -g (x i) := by
      simp_rw [he]
      rw [integral_finsetSum _ (fun j _ => (hstepInt j).const_mul _)]
      simp_rw [integral_const_mul, hstep', Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp [integral_neg, hNodes] at hInt
    linarith
  have hcnt : Fintype.card ι = n+1 := by
    have h := Finset.card_filter_le (Finset.univ : Finset ι) (fun i => 0 < (x i : ℝ))
    rw [Finset.card_univ] at h
    change pos.card ≤ Fintype.card ι at h
    change Fintype.card ι ≤ n+1 at hcard
    omega
  have hpos : pos = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    simp [hcnt,hfull])
  have hp (i : ι) : 0 < (x i : ℝ) := by
    have hmem : i ∈ pos := hpos ▸ Finset.mem_univ i
    change i ∈ Finset.univ.filter (fun j => 0 < (x j : ℝ)) at hmem
    exact (Finset.mem_filter.mp hmem).2
  exact ⟨ι,inst,w,x,hcnt,hinj,hw,fun i => ⟨hp i,hright i⟩,hmass,hstep'⟩

#print axioms arbitrary_times_interior_rival

#print axioms one_sign_interpolation

end
end Calipse
