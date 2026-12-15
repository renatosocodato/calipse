import CalipseRamp
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Convex.StdSimplex

/-! Continuity of the normalized node functions, including the ramp, and
the compactness steps used for local stability. -/
namespace Calipse

open Set Filter
open scoped Topology
noncomputable section

abbrev ClosedUnit := Set.Icc (0 : ℝ) 1

private def stepSlope (t x : ℝ) : ℝ := dslope (fun y : ℝ => 1-y^t) 1 x

private theorem stepSlope_continuous (t : ℝ) (ht : 0 < t) : Continuous (stepSlope t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x = 1
  · subst x
    exact continuousAt_dslope_same.mpr
      ((Real.hasDerivAt_rpow_const (x := 1) (p := t) (Or.inl one_ne_zero)).const_sub 1).differentiableAt
  · exact (continuousAt_dslope_of_ne h).mpr
      (continuousAt_const.sub (Real.continuous_rpow_const ht.le).continuousAt)

private theorem slope_at_one (t : ℝ) : stepSlope t 1 = -t := by
  unfold stepSlope
  rw [dslope_same]
  simpa only [Real.one_rpow,mul_one] using
    ((Real.hasDerivAt_rpow_const (x := 1) (p := t) (Or.inl one_ne_zero)).const_sub (1 : ℝ)).deriv

private theorem slope_below_one (t x : ℝ) (hx : x < 1) :
    stepSlope t x = (1-x^t)/(x-1) := by
  unfold stepSlope
  rw [dslope_of_ne _ hx.ne, slope_fun_def_field]
  simp

/-- This coordinate represents an interior node, a jump or a normalized
ramp using the same continuous map on the closed interval. -/
def normalizedNode (T t : ℝ) (x : ClosedUnit) : ℝ := stepSlope t x / stepSlope T x

private theorem positive_residual {x t : ℝ} (hx : 0 ≤ x) (h : x < 1) (ht : 0 < t) :
    0 < 1-x^t := by
  apply sub_pos.mpr
  exact (Real.rpow_lt_rpow hx h ht).trans_eq (Real.one_rpow _)

theorem normalizedNode_continuous (T t : ℝ) (hT : 0 < T) (ht : 0 < t) :
    Continuous (normalizedNode T t) := by
  apply ((stepSlope_continuous t ht).comp continuous_subtype_val).div
    ((stepSlope_continuous T hT).comp continuous_subtype_val)
  intro x
  change stepSlope T (x : ℝ) ≠ 0
  rcases lt_or_eq_of_le x.2.2 with hx | hx
  · rw [slope_below_one T _ hx]
    exact div_ne_zero (positive_residual x.2.1 hx hT).ne' (sub_ne_zero.mpr hx.ne)
  · rw [hx,slope_at_one]
    exact neg_ne_zero.mpr hT.ne'

theorem normalizedNode_one (T t : ℝ) (x : ClosedUnit) (hx : (x : ℝ) = 1) :
    normalizedNode T t x = t/T := by
  simp [normalizedNode,hx,slope_at_one]

theorem normalizedNode_below_one (T t : ℝ) (x : ClosedUnit) (hx : (x : ℝ) < 1)
    (hT : 0 < T) :
    normalizedNode T t x = (1-(x : ℝ)^t)/(1-(x : ℝ)^T) := by
  unfold normalizedNode
  rw [slope_below_one t _ hx,slope_below_one T _ hx]
  have h := positive_residual x.2.1 hx hT
  field_simp [sub_ne_zero.mpr hx.ne,h.ne']

private def zeroNode : ClosedUnit := ⟨0,by norm_num⟩
private def oneNode : ClosedUnit := ⟨1,by norm_num⟩

private theorem nodes_distinct : zeroNode ≠ oneNode := fun h =>
  zero_ne_one (congrArg Subtype.val h)

private theorem sum_without_endpoints {M : Type*} [AddCommMonoid M]
    (S : Finset ClosedUnit) (f : ClosedUnit → M) :
    ∑ x ∈ S, f x = (∑ x ∈ (S.erase zeroNode).erase oneNode, f x) +
      (if zeroNode ∈ S then f zeroNode else 0) +
      (if oneNode ∈ S then f oneNode else 0) := by
  classical
  have remove (A : Finset ClosedUnit) (a : ClosedUnit) :
      ∑ x ∈ A, f x = (∑ x ∈ A.erase a, f x) + (if a ∈ A then f a else 0) := by
    by_cases h : a ∈ A
    · rw [if_pos h,Finset.sum_erase_add _ _ h]
    · simp [h]
  calc
    _ = _ := remove S zeroNode
    _ = _ := by
      rw [remove (S.erase zeroNode) oneNode]
      simp only [Finset.mem_erase,ne_eq,nodes_distinct.symm,not_false_eq_true,true_and]
      ac_rfl

/-- All signed weights on at most d closed nodes are identified by d
distinct positive times. The condition accounts for both endpoint shapes. -/
theorem normalized_weights_unique {d : ℕ} (T : ℝ) (hT : 0 < T)
    (times : Fin d → ℝ) (htm : StrictMono times) (ht : ∀ i, 0 < times i)
    (S : Finset ClosedUnit) (hS : S.card ≤ d) (c : ClosedUnit → ℝ)
    (hmatch : ∀ i, ∑ x ∈ S, c x * normalizedNode T (times i) x = 0) :
    ∀ x ∈ S, c x = 0 := by
  classical
  let I := (S.erase zeroNode).erase oneNode
  have hinterior (x : ClosedUnit) (hx : x ∈ I) : (x : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨hOne,hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨hZero,_⟩ := Finset.mem_erase.mp hx
    exact ⟨lt_of_le_of_ne x.2.1 (fun h => hZero (Subtype.ext h.symm)),
      lt_of_le_of_ne x.2.2 (fun h => hOne (Subtype.ext h))⟩
  let rates : Finset ℝ := I.image (fun x : ClosedUnit => Real.log (x : ℝ))
  have hrneg (a : ℝ) (ha : a ∈ rates) : a < 0 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact Real.log_neg (hinterior x hx).1 (hinterior x hx).2
  have hi : Set.InjOn (fun x : ClosedUnit => Real.log (x : ℝ)) I := fun x hx y hy he =>
    Subtype.ext (Real.strictMonoOn_log.injOn (hinterior x hx).1 (hinterior y hy).1 he)
  have hc : rates.card = I.card := Finset.card_image_of_injOn hi
  let node (a : ℝ) : ClosedUnit :=
    if h : Real.exp a ≤ 1 then ⟨Real.exp a,(Real.exp_pos _).le,h⟩ else oneNode
  let w (a : ℝ) := c (node a)/(1-(node a : ℝ)^T)
  have hnode (x : ClosedUnit) (hx : x ∈ I) : node (Real.log (x : ℝ)) = x := by
    have hex := Real.exp_log (hinterior x hx).1
    unfold node
    rw [dif_pos (show Real.exp (Real.log (x : ℝ)) ≤ 1 by rw [hex]; exact x.2.2)]
    exact Subtype.ext hex
  let jmp := if zeroNode ∈ S then c zeroNode else 0
  let ramp := if oneNode ∈ S then c oneNode/T else 0
  have htotal : S.card = I.card + (if zeroNode ∈ S then 1 else 0) +
      (if oneNode ∈ S then 1 else 0) := by
    simpa [I] using sum_without_endpoints S (fun _ => (1 : ℕ))
  have hjc : (if jmp = 0 then 0 else 1 : ℕ) ≤ (if zeroNode ∈ S then 1 else 0) := by
    by_cases hx : zeroNode ∈ S
    · simp only [if_pos hx]; split <;> decide
    · simp [jmp,hx]
  have hrc : (if ramp = 0 then 0 else 1 : ℕ) ≤ (if oneNode ∈ S then 1 else 0) := by
    by_cases hx : oneNode ∈ S
    · simp only [if_pos hx]; split <;> decide
    · simp [ramp,hx]
  have hrepr (i : Fin d) : (∑ x ∈ S, c x * normalizedNode T (times i) x) =
      signedStepRamp rates w jmp ramp (times i) := by
    rw [sum_without_endpoints S _]
    have hZ : normalizedNode T (times i) zeroNode = 1 := by
      rw [normalizedNode_below_one _ _ _ (by norm_num [zeroNode]) hT]
      change (1-(0 : ℝ)^times i)/(1-(0 : ℝ)^T) = 1
      simp [Real.zero_rpow (ht i).ne',Real.zero_rpow hT.ne']
    have hO : normalizedNode T (times i) oneNode = times i/T :=
      normalizedNode_one T _ _ rfl
    rw [hZ,hO,mul_one]
    have hr : (if oneNode ∈ S then c oneNode*(times i/T) else 0) = ramp*times i := by
      by_cases h : oneNode ∈ S <;> simp only [ramp,h,if_true,if_false,zero_mul]
      ring
    rw [hr]
    change (∑ x ∈ I, c x*normalizedNode T (times i) x) + jmp + ramp*times i = _
    unfold signedStepRamp signedStep rates
    rw [Finset.sum_image (fun _ hx _ hy he => hi hx hy he)]
    congr 1
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    rw [normalizedNode_below_one _ _ _ (hinterior x hx).2 hT]
    dsimp only [w]
    rw [hnode x hx,
      Real.rpow_def_of_pos (hinterior x hx).1]
    ring
  obtain ⟨hj,hr,hw⟩ := closed_visible_weights_unique w jmp ramp hrneg times htm ht
    (by omega) (fun i => (hrepr i).symm.trans (hmatch i))
  intro x hx
  by_cases hz : x = zeroNode
  · subst x
    simpa [jmp,hx] using hj
  by_cases ho : x = oneNode
  · subst x
    have hh : c oneNode/T = 0 := by simpa [ramp,hx] using hr
    exact (div_eq_zero_iff.mp hh).resolve_right hT.ne'
  have hxi : x ∈ I := Finset.mem_erase.mpr ⟨ho,Finset.mem_erase.mpr ⟨hz,hx⟩⟩
  have hh := hw _ (Finset.mem_image.mpr ⟨x,hxi,rfl⟩ : Real.log (x : ℝ) ∈ rates)
  dsimp only [w] at hh
  rw [hnode x hxi] at hh
  exact (div_eq_zero_iff.mp hh).resolve_right (positive_residual x.2.1 (hinterior x hxi).2 hT).ne'

#print axioms normalized_weights_unique

/-- A convergent image in a Hausdorff space forces a compact parameter
sequence into every neighbourhood of the target fibre. -/
theorem compact_fiber_proximity {X Y Ω : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {l : Filter Ω} {z : Ω → X} {f : X → Y} (hf : Continuous f)
    {y : Y} (hlim : Tendsto (f ∘ z) l (𝓝 y)) :
    Tendsto z l (𝓝ˢ {x | f x = y}) := by
  apply isCompact_univ.tendsto_nhdsSet_of_mapClusterPt (by filter_upwards with _; exact mem_univ _)
  intro x _ hx
  have hc : ClusterPt (f x) (𝓝 y) := hx.map hf.continuousAt
    (by simpa only [Filter.Tendsto,Filter.map_map] using hlim)
  exact eq_of_nhds_neBot hc

/-- An output continuous at each point in the target fibre and constant
there converges as the normalized readings approach the target. -/
theorem compact_fiber_output {X Y E Ω : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace E]
    {l : Filter Ω} {z : Ω → X} {f : X → Y} {g : X → E}
    (hf : Continuous f) {y : Y} {v : E} (hlim : Tendsto (f ∘ z) l (𝓝 y))
    (hfibre : ∀ x, f x = y → g x = v ∧ ContinuousAt g x) :
    Tendsto (g ∘ z) l (𝓝 v) := by
  have h := compact_fiber_proximity hf hlim
  refine Filter.tendsto_def.mpr fun U hU => ?_
  have hG : g ⁻¹' U ∈ 𝓝ˢ {x | f x = y} := by
    refine mem_nhdsSet_iff_forall.mpr fun x hx => ?_
    obtain ⟨he,hc⟩ := hfibre x hx
    exact hc.preimage_mem_nhds (he ▸ hU)
  exact h hG

#print axioms normalizedNode_continuous
#print axioms compact_fiber_output
abbrev ShapeParams (n : ℕ) := (stdSimplex ℝ (Fin n)) × (Fin n → ClosedUnit)

def normalizedMean (T : ℝ) (times : Fin d → ℝ) (p : ShapeParams n) : Fin d → ℝ :=
  fun j => ∑ i, p.1.val i * normalizedNode T (times j) (p.2 i)

private def shapeMass (p : ShapeParams n) (x : ClosedUnit) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => p.2 i = x), p.1.val i

def unitLastReadingPlateau (T : ℝ) (p : ShapeParams n) : ℝ :=
  ∑ i, p.1.val i/(1-(p.2 i : ℝ)^T)

private theorem sum_by_node (p : ShapeParams n) (S : Finset ClosedUnit)
    (hS : ∀ i, p.2 i ∈ S) (f : ClosedUnit → ℝ) :
    (∑ i, p.1.val i*f (p.2 i)) = ∑ x ∈ S, shapeMass p x*f x := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
    (fun i _ => hS i) (fun i => p.1.val i * f (p.2 i))]
  apply Finset.sum_congr rfl
  intro x _
  unfold shapeMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem normalizedMean_continuous (T : ℝ) (times : Fin d → ℝ) (hT : 0 < T)
    (ht : ∀ i, 0 < times i) : Continuous (normalizedMean T times (n := n)) := by
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).mul
    ((normalizedNode_continuous T _ hT (ht i)).comp ((continuous_apply j).comp continuous_snd))

private theorem shapeMass_equal_in_fiber {n : ℕ} (T : ℝ) (hT : 0 < T)
    (times : Fin (2*n) → ℝ) (htm : StrictMono times) (ht : ∀ i, 0 < times i)
    (p q : ShapeParams n) (hpq : normalizedMean T times p = normalizedMean T times q) :
    shapeMass p = shapeMass q := by
  classical
  let L : Finset ClosedUnit := Finset.univ.image p.2
  let R : Finset ClosedUnit := Finset.univ.image q.2
  let S := L ∪ R
  let c (x : ClosedUnit) := shapeMass p x - shapeMass q x
  have hL : L.card ≤ n := (Finset.card_image_le).trans_eq (by simp)
  have hR : R.card ≤ n := (Finset.card_image_le).trans_eq (by simp)
  have hS : S.card ≤ 2*n := (Finset.card_union_le _ _).trans (by omega)
  have hpu (i : Fin n) : p.2 i ∈ S := Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hqu (i : Fin n) : q.2 i ∈ S := Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hmatch (i : Fin (2*n)) :
      ∑ x ∈ S, c x * normalizedNode T (times i) x = 0 := by
    simp_rw [c,sub_mul,Finset.sum_sub_distrib,← sum_by_node p S hpu,← sum_by_node q S hqu]
    exact sub_eq_zero.mpr (congrFun hpq i)
  have hc := normalized_weights_unique T hT times htm ht S hS c hmatch
  funext x
  by_cases hx : x ∈ S
  · exact sub_eq_zero.mp (hc x hx)
  · have hb (i : Fin n) : p.2 i ≠ x := fun he => hx (he ▸ hpu i)
    have hq (i : Fin n) : q.2 i ≠ x := fun he => hx (he ▸ hqu i)
    simp [shapeMass,hb,hq]

/-- At the target fibre every candidate retains exactly the interior
support, even when the candidate was initially allowed zero weights,
coincident nodes and both endpoint shapes. The plateau is constant and
continuous at all points in this fibre. -/
theorem normalized_fiber_plateau {n : ℕ} (T : ℝ) (hT : 0 < T)
    (times : Fin (2*n) → ℝ) (htm : StrictMono times) (ht : ∀ i, 0 < times i)
    (p q : ShapeParams n) (hqin : ∀ i, (q.2 i : ℝ) < 1)
    (hqpos : ∀ i, 0 < q.1.val i) (hqinj : Function.Injective q.2)
    (hpq : normalizedMean T times p = normalizedMean T times q) :
    unitLastReadingPlateau T p = unitLastReadingPlateau T q ∧
      ContinuousAt (unitLastReadingPlateau T (n := n)) p := by
  classical
  let L : Finset ClosedUnit := Finset.univ.image p.2
  let R : Finset ClosedUnit := Finset.univ.image q.2
  have hL : L.card ≤ n := (Finset.card_image_le).trans_eq (by simp)
  have hR : R.card = n := by simp [R,Finset.card_image_of_injective _ hqinj]
  have hmass := shapeMass_equal_in_fiber T hT times htm ht p q hpq
  have hsub : R ⊆ L := by
    intro x hx
    by_contra he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    have h0p (j : Fin n) : p.2 j ≠ q.2 i := fun hz =>
      he (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hz⟩)
    have h0 : shapeMass p (q.2 i) = 0 := by simp [shapeMass,h0p]
    have hi : i ∈ Finset.univ.filter (fun j => q.2 j = q.2 i) := by simp
    have hpos : 0 < shapeMass q (q.2 i) := Finset.sum_pos'
      (fun j _ => q.1.property.1 j) ⟨i,hi,hqpos i⟩
    rw [← hmass,h0] at hpos
    exact (lt_irrefl _) hpos
  have hLR : R = L := Finset.eq_of_subset_of_card_le hsub (hR ▸ hL)
  have hp (i : Fin n) : (p.2 i : ℝ) < 1 := by
    have hi : p.2 i ∈ R := hLR ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    exact hj ▸ hqin j
  constructor
  · unfold unitLastReadingPlateau
    simp_rw [div_eq_mul_inv]
    rw [sum_by_node p R (fun i => hLR ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun x => (1-(x : ℝ)^T)⁻¹),
      sum_by_node q R (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun x => (1-(x : ℝ)^T)⁻¹),hmass]
  · unfold unitLastReadingPlateau
    apply tendsto_finsetSum
    intro i _
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).continuousAt.div
      (continuous_const.sub ((Real.continuous_rpow_const hT.le).comp
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)))).continuousAt
      (positive_residual (p.2 i).2.1 (hp i) hT).ne'

/-- The plateau ratios of every convergent sequence of normalized
traces converge to the unique target plateau ratio. Multiplication by
the last absolute reading restores the physical plateau. -/
theorem normalized_plateau_stable {n : ℕ} {Ω : Type*} {l : Filter Ω}
    {z : Ω → ShapeParams n} (T : ℝ) (hT : 0 < T)
    (times : Fin (2*n) → ℝ) (htm : StrictMono times) (ht : ∀ i, 0 < times i)
    (q : ShapeParams n) (hqin : ∀ i, (q.2 i : ℝ) < 1)
    (hqpos : ∀ i, 0 < q.1.val i) (hqinj : Function.Injective q.2)
    (hlim : Tendsto (normalizedMean T times ∘ z) l (𝓝 (normalizedMean T times q)))
    {last : Ω → ℝ} {a : ℝ} (hlast : Tendsto last l (𝓝 a)) :
    Tendsto (fun u => last u * unitLastReadingPlateau T (z u)) l
      (𝓝 (a * unitLastReadingPlateau T q)) := by
  have h := compact_fiber_output (normalizedMean_continuous T times hT ht) hlim
    (fun p hp => normalized_fiber_plateau T hT times htm ht p q hqin hqpos hqinj hp)
  exact hlast.mul h

#print axioms normalized_plateau_stable


end
end Calipse
