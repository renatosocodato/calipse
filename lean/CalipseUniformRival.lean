import AtomicAggregation
import FirstContact
import TargetPositivity

/-! The absolute uniform-grid rival via endpoint-mass subtraction. -/

namespace Calipse

open Finset Matrix Set MeasureTheory BoundaryRealization
noncomputable section

def minusEndpoint (m : ℕ → ℝ) (r : ℝ) (k : ℕ) : ℝ := m k - r

private theorem hankel_subtract_endpoint (m : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    hankel n (minusEndpoint m r) =
      FirstContact.ray (hankel n m) (fun _ _ => (-1 : ℝ)) r := by
  ext i j
  simp [hankel, minusEndpoint, FirstContact.ray, sub_eq_add_neg]

private theorem localizing_subtract_endpoint (m : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    localizing n (minusEndpoint m r) = localizing n m := by
  ext i j
  simp [localizing, hankel, minusEndpoint, sub_sub_sub_cancel_right]

/-- From a positive Hankel and localizing matrix, remove the first positive
mass at x=1 until the Hankel reaches its singular boundary. -/
theorem first_endpoint_subtraction {n : ℕ} (m : ℕ → ℝ)
    (hH : (hankel (n+1) m).PosDef) (hK : (localizing n m).PosDef) :
    ∃ r : ℝ, 0 < r ∧
      (∀ t ∈ Ico 0 r, (hankel (n+1) (minusEndpoint m t)).PosDef) ∧
      (hankel (n+1) (minusEndpoint m r)).PosSemidef ∧
      (hankel (n+1) (minusEndpoint m r)).det = 0 := by
  let D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun _ _ => -1
  have hd : D.IsHermitian := by
    apply isHermitian_iff_isSymm.mpr
    rfl
  obtain ⟨r, hr, hpre, hps, _, hdet⟩ :=
    FirstContact.exists_first_contact _ D _ 0 hH hK hd isHermitian_zero 0 (by norm_num [D])
  have he (t : ℝ) : FirstContact.ray (localizing n m) 0 t = localizing n m := by
    simp [FirstContact.ray]
  rw [he] at hdet
  exact ⟨r, hr, fun t ht => by rw [hankel_subtract_endpoint]; exact (hpre t ht).1,
    by rwa [hankel_subtract_endpoint],
    by rw [hankel_subtract_endpoint]; exact hdet.resolve_right (hK.posSemidef.posDef_iff_det_ne_zero.mp hK)⟩

/-- At the first singularity the residual measure has exactly n positive
interior atoms. The removed endpoint contributes zero to every step reading. -/
theorem uniform_absolute_rival {n : ℕ} (hn : 0 < n) (m : ℕ → ℝ)
    (hH : (hankel (n+1) m).PosDef) (hK : (localizing n m).PosDef) :
    ∃ (S : Finset ℝ) (w : ℝ → ℝ) (r : ℝ),
      0 < r ∧ r < m 0 ∧ S.card = n ∧
      (∀ x ∈ S, 0 < w x ∧ x ∈ Ioo (0 : ℝ) 1) ∧
      atomicMoment S w 0 = m 0 - r ∧
      (∀ j ≤ 2*n, m 0 - m j = ∑ x ∈ S, w x * (1 - x^j)) := by
  obtain ⟨r, hr, _, hps, hdet⟩ := first_endpoint_subtraction m hH hK
  have hK' : (localizing n (minusEndpoint m r)).PosDef := by
    rwa [localizing_subtract_endpoint]
  obtain ⟨k, a, x, ha, hm⟩ :=
    HausdorffCriterion.hausdorff_sufficient _ hps hK'.posSemidef
  obtain ⟨S, w, hw, hx, hrw⟩ :=
    AtomicAggregation.aggregate_moments (fun i => (x i : ℝ)) a (fun i => (x i).2) ha
  have hrep (j : ℕ) (hj : j ≤ 2*n) : minusEndpoint m r j = atomicMoment S w j :=
    (hm j hj).trans (hrw j)
  obtain ⟨hc, hi⟩ := boundary_support (minusEndpoint m r) S w hw hx hrep hdet hK'
  have hmass := (hrep 0 (by omega)).symm
  have hs : S.Nonempty := Finset.card_pos.mp (hc ▸ hn)
  have hpos : 0 < atomicMoment S w 0 := by
    simp only [atomicMoment, pow_zero, mul_one]
    exact Finset.sum_pos hw hs
  refine ⟨S, w, r, hr, by change atomicMoment S w 0 = m 0 - r at hmass; linarith,
    hc, fun x hx => ⟨hw x hx, hi x hx⟩, hmass, ?_⟩
  intro j hj
  calc
    m 0 - m j = minusEndpoint m r 0 - minusEndpoint m r j := by simp [minusEndpoint]
    _ = atomicMoment S w 0 - atomicMoment S w j := by rw [hrep 0 (by omega), hrep j hj]
    _ = ∑ x ∈ S, w x * (1 - x^j) := by
      simp only [atomicMoment, pow_zero, mul_one, ← Finset.sum_sub_distrib, mul_sub]

/-- The uniform-grid specialization applies to the actual infinite-support
probability law on the interval. Unit mass specifies the target plateau. -/
theorem uniform_probability_rival {n : ℕ} (hn : 0 < n)
    (μ : Measure TargetPositivity.UnitInterval) [IsProbabilityMeasure μ]
    (hs : μ.support.Infinite) :
    ∃ (S : Finset ℝ) (w : ℝ → ℝ) (p : ℝ),
      0 < p ∧ p < 1 ∧ S.card = n ∧
      (∀ x ∈ S, 0 < w x ∧ x ∈ Ioo (0 : ℝ) 1) ∧
      (∑ x ∈ S, w x) = p ∧
      (∀ j ≤ 2*n, 1 - TargetPositivity.moment μ j = ∑ x ∈ S, w x * (1 - x^j)) := by
  obtain ⟨hH, hK⟩ := TargetPositivity.target_matrices_posDef μ hs n
  obtain ⟨S, w, r, hr, hr', hcard, hsupport, hm, hmatch⟩ :=
    uniform_absolute_rival hn _ hH hK
  have h0 : TargetPositivity.moment μ 0 = 1 := by simp [TargetPositivity.moment]
  rw [h0] at hr' hm
  refine ⟨S, w, 1-r, by linarith, by linarith, hcard, hsupport, ?_, ?_⟩
  · simpa only [atomicMoment, pow_zero, mul_one] using hm
  · simpa only [h0] using hmatch

#print axioms first_endpoint_subtraction
#print axioms uniform_absolute_rival
#print axioms uniform_probability_rival

end
end Calipse
