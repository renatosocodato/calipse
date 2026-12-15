import CalipseEndpoint
import HausdorffDual
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Support

/-! Compact moment-hull steps, independent of the particular sampling functions. -/

namespace Calipse

open Set MeasureTheory
open scoped Topology

noncomputable section

private abbrev Parameters (X : Type*) (k : ℕ) :=
  (stdSimplex ℝ (Fin k)) × (Fin k → X)

private def mixture {X : Type*} {d k : ℕ} (curve : X → Fin d → ℝ)
    (p : Parameters X k) : Fin d → ℝ :=
  ∑ i, p.1.val i • curve (p.2 i)

private theorem continuous_mixture {X : Type*} [TopologicalSpace X] {d k : ℕ}
    (curve : X → Fin d → ℝ) (h : Continuous curve) :
    Continuous (mixture (k := k) curve) := by
  unfold mixture
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
    (h.comp ((continuous_apply i).comp continuous_snd))

theorem compact_curve_hull {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {d : ℕ} (curve : X → Fin d → ℝ) (h : Continuous curve) :
    IsCompact (convexHull ℝ (range curve)) := by
  classical
  have hEq : convexHull ℝ (range curve) = ⋃ k : Fin (d+2), range (mixture (k := k.val) curve) := by
    ext y
    constructor
    · intro hy
      obtain ⟨ι, inst, z, w, hz, hzInd, hw, hwSum, hSum⟩ :=
        eq_pos_convex_span_of_mem_convexHull hy
      letI := inst
      have bound := hzInd.card_le_finrank_succ
      have hdim := Submodule.finrank_le (vectorSpan ℝ (range z))
      have hdim' : Module.finrank ℝ (Fin d → ℝ) = d := by simp
      let k : Fin (d+2) := ⟨Fintype.card ι, Nat.lt_succ_of_le
        (bound.trans (Nat.add_le_add_right (hdim.trans_eq hdim') 1))⟩
      let e := (Fintype.equivFin ι).symm
      have hnode (i : ι) : ∃ x, curve x = z i := hz ⟨i, rfl⟩
      choose node hnode using hnode
      refine mem_iUnion.mpr ⟨k, ?_⟩
      let weight : stdSimplex ℝ (Fin k.val) :=
        ⟨fun i => w (e i), fun i => (hw (e i)).le, (e.sum_comp w).trans hwSum⟩
      refine ⟨(weight, fun i => node (e i)), ?_⟩
      change (∑ i, w (e i) • curve (node (e i))) = y
      simp only [hnode]
      exact (e.sum_comp (fun i => w i • z i)).trans hSum
    · intro h
      obtain ⟨k, p, rfl⟩ := mem_iUnion.mp h
      exact mem_convexHull_of_exists_fintype p.1.val (fun i => curve (p.2 i))
        p.1.property.1 p.1.property.2 (fun i => ⟨_, rfl⟩) rfl
  rw [hEq]
  exact isCompact_iUnion fun k => isCompact_range (continuous_mixture (k := k.val) curve h)

/-- The level-set condition gives a full-dimensional hull on an infinite
parameter space. A proper affine span would supply a constant functional. -/
theorem curve_hull_interior_nonempty {X : Type*} [Infinite X] {d : ℕ}
    (curve : X → Fin d → ℝ)
    (hzero : ∀ l : StrongDual ℝ (Fin d → ℝ), l ≠ 0 → ∀ u : ℝ,
      {x : X | l (curve x) = u}.Finite) :
    (interior (convexHull ℝ (range curve))).Nonempty := by
  classical
  rw [(convex_convexHull ℝ (range curve)).interior_nonempty_iff_affineSpan_eq_top]
  rw [affineSpan_convexHull]
  let S := affineSpan ℝ (range curve)
  let x₀ : X := Classical.choice (inferInstance : Nonempty X)
  have hx₀ : curve x₀ ∈ S := subset_affineSpan ℝ _ ⟨x₀, rfl⟩
  change S = ⊤
  by_contra hs
  have hdir : S.direction < ⊤ := lt_top_iff_ne_top.mpr (fun h => hs ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨_, hx₀⟩).mp h))
  obtain ⟨f, hf, hk⟩ := S.direction.exists_le_ker_of_lt_top hdir
  let l : StrongDual ℝ (Fin d → ℝ) := f.toContinuousLinearMap
  have hl : l ≠ 0 := by
    intro he
    apply hf
    exact congrArg ContinuousLinearMap.toLinearMap he
  have hall (x : X) : l (curve x) = l (curve x₀) := by
    have hx : curve x ∈ S := subset_affineSpan ℝ _ ⟨x, rfl⟩
    have hz := hk (S.vsub_mem_direction hx hx₀)
    change f (curve x - curve x₀) = 0 at hz
    change f (curve x) = f (curve x₀)
    rwa [map_sub, sub_eq_zero] at hz
  have hfin := hzero l hl (l (curve x₀))
  exact Set.infinite_univ (hfin.subset (fun x _ => hall x))

/-- An infinite-support mixture is interior when every nonconstant
supporting function has only finitely many zeros along the curve. -/
theorem curve_barycenter_interior {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {d : ℕ} (curve : X → Fin d → ℝ) (h : Continuous curve)
    (μ : Measure X) [IsProbabilityMeasure μ] (hs : μ.support.Infinite)
    (hinit : (interior (convexHull ℝ (range curve))).Nonempty)
    (hzero : ∀ l : StrongDual ℝ (Fin d → ℝ), l ≠ 0 → ∀ u : ℝ,
      {x : X | l (curve x) = u}.Finite) :
    (∫ x, curve x ∂μ) ∈ interior (convexHull ℝ (range curve)) := by
  by_contra hb
  obtain ⟨l, hl, hle⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point
      (convex_convexHull ℝ (range curve)) hb hinit
  let m := ∫ x, curve x ∂μ
  let g : X → ℝ := fun x => l m - l (curve x)
  have hg (x : X) : 0 ≤ g x := sub_nonneg.mpr (hle _ (subset_convexHull ℝ _ ⟨x,rfl⟩))
  have hgc : Continuous g := continuous_const.sub (l.continuous.comp h)
  have hgi : Integrable g μ := hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hci : Integrable curve μ := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨x,hx,hxz⟩ := hs.exists_notMem_finite (hzero l hl (l m))
  have hxg : g x ≠ 0 := fun hgz => hxz (sub_eq_zero.mp hgz).symm
  have hpos : 0 < ∫ x, g x ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun x => hg x) hgi).mpr
    exact (Measure.mem_support_iff_forall x).mp hx _ <|
      (isOpen_ne_fun hgc continuous_const).mem_nhds hxg
  have hgi0 : (∫ x, g x ∂μ) = 0 := by
    unfold g
    rw [integral_sub (integrable_const _) (l.integrable_comp hci), integral_const,
      l.integral_comp_comm hci]
    simp [m]
  rwa [hgi0, lt_self_iff_false] at hpos

/-- The compact residual on the frontier has a finite positive
representation with atoms in the zero set of one supporting function. -/
theorem curve_frontier_atoms {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {d : ℕ} (curve : X → Fin d → ℝ) (h : Continuous curve) {q : Fin d → ℝ}
    (hq : q ∈ frontier (convexHull ℝ (range curve)))
    (hinit : (interior (convexHull ℝ (range curve))).Nonempty) :
    ∃ (l : StrongDual ℝ (Fin d → ℝ)) (_ : l ≠ 0)
      (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (x : ι → X),
      (∀ a, l (curve a) ≤ l q) ∧ Function.Injective x ∧ (∀ i, 0 < w i) ∧
      (∑ i, w i) = 1 ∧ (∑ i, w i • curve (x i)) = q ∧
      ∀ i, l (curve (x i)) = l q := by
  have hc := compact_curve_hull curve h
  have hqm : q ∈ convexHull ℝ (range curve) := by
    have hh := hq.1
    rwa [hc.isClosed.closure_eq] at hh
  obtain ⟨l, hl, hle⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point
      (convex_convexHull ℝ (range curve)) hq.2 hinit
  obtain ⟨ι, inst, z, w, hz, hind, hw, hwSum, hSum⟩ :=
    eq_pos_convex_span_of_mem_convexHull hqm
  letI := inst
  have hx (i : ι) : ∃ a : X, curve a = z i := hz ⟨i,rfl⟩
  choose x he using hx
  have hle' (a : X) : l (curve a) ≤ l q := hle _ (subset_convexHull ℝ _ ⟨a,rfl⟩)
  have heq : ∑ i, w i • curve (x i) = q := by simpa only [he] using hSum
  have hsum : ∑ i, w i * (l q - l (curve (x i))) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hwSum, one_mul]
    have hlz := congrArg l heq
    simpa [map_sum, map_smul] using sub_eq_zero.mpr hlz.symm
  have hnon (i : ι) : 0 ≤ w i * (l q - l (curve (x i))) :=
    mul_nonneg (hw i).le (sub_nonneg.mpr (hle' _))
  have hInject : Function.Injective x := fun i j heq => hind.injective (by rw [← he i, ← he j, heq])
  refine ⟨l, hl, ι, inst, w, x, hle', hInject, hw, hwSum, heq, fun i => ?_⟩
  have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnon i)).mp hsum i (Finset.mem_univ _)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (hw i).ne')).symm

theorem strict_support_on_interior {d : ℕ} {K : Set (Fin d → ℝ)}
    {m : Fin d → ℝ} {u : ℝ} (hm : m ∈ interior K)
    {l : StrongDual ℝ (Fin d → ℝ)} (hl : l ≠ 0)
    (hmax : ∀ a ∈ K, l a ≤ u) : l m < u := by
  have hc : l '' interior K ⊆ Iic u :=
    image_subset_iff.mpr (fun x hx => hmax x (interior_subset hx))
  have ho : IsOpen (l '' interior K) := l.isOpenMap_of_ne_zero hl _ isOpen_interior
  have hh := interior_maximal hc ho ⟨m, hm, rfl⟩
  rwa [interior_Iic] at hh

/-- The subtracted endpoint is absent from the exposed face. The interior
target evaluates strictly below the supporting functional at the boundary. -/
theorem removed_endpoint_off_face {d : ℕ} {K : Set (Fin d → ℝ)}
    {m e q : Fin d → ℝ} {r : ℝ} (hm : m ∈ interior K)
    {l : StrongDual ℝ (Fin d → ℝ)} (hl : l ≠ 0)
    (hmax : ∀ a ∈ K, l a ≤ l q) (hr : 0 < r)
    (hdecomp : m = r • e + (1-r) • q) :
    l e < l q := by
  have hstrict := strict_support_on_interior hm hl hmax
  have hh := congrArg l hdecomp
  simp only [map_add, map_smul, smul_eq_mul] at hh
  by_contra! h
  nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h)]

#print axioms removed_endpoint_off_face
#print axioms curve_hull_interior_nonempty
#print axioms curve_frontier_atoms
#print axioms compact_curve_hull
#print axioms curve_barycenter_interior

end
end Calipse
