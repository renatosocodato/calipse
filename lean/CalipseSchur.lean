import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quadratic characterization of the Schur plateau and extension from vertices. -/
namespace Calipse

open Matrix Set

noncomputable section

def schurValue {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  v ⬝ᵥ (K⁻¹ *ᵥ v)

def schurObjective {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (v b : Fin n → ℝ) : ℝ :=
  2 * (v ⬝ᵥ b) - b ⬝ᵥ (K *ᵥ b)

private theorem det_unit_of_posDef {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) : IsUnit K.det :=
  (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit

private theorem mulVec_schur_solution {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) (v : Fin n → ℝ) :
    K *ᵥ (K⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (det_unit_of_posDef hK), one_mulVec]

theorem schur_attained {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) (v : Fin n → ℝ) :
    schurObjective K v (K⁻¹ *ᵥ v) = schurValue K v := by
  unfold schurObjective schurValue
  rw [mulVec_schur_solution hK, dotProduct_comm (K⁻¹ *ᵥ v) v]
  ring

theorem schur_objective_le {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) (v b : Fin n → ℝ) : schurObjective K v b ≤ schurValue K v := by
  let c := K⁻¹ *ᵥ v
  have hc : K *ᵥ c = v := mulVec_schur_solution hK v
  have hs : Kᵀ = K := (isHermitian_iff_isSymm.mp hK.isHermitian).eq
  have hsym : c ⬝ᵥ (K *ᵥ b) = b ⬝ᵥ v := by
    conv_lhs => rw [← hs]
    rw [dotProduct_transpose_mulVec, hc]
  have h := hK.posSemidef.dotProduct_mulVec_nonneg (b - c)
  simp only [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, hc, hsym,
    dotProduct_comm b v, dotProduct_comm c v] at h
  change 2 * (v ⬝ᵥ b) - b ⬝ᵥ (K *ᵥ b) ≤ v ⬝ᵥ c
  linarith

/-- The sublevel set of the Schur value is convex on any convex data domain
where the block is positive definite and its entries are linear in the data. -/
theorem schur_sublevel_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (K : E →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (v : E →ₗ[ℝ] (Fin n → ℝ))
    {s : Set E} (hs : Convex ℝ s) (hK : ∀ x ∈ s, (K x).PosDef) (P : ℝ) :
    Convex ℝ {x ∈ s | schurValue (K x) (v x) ≤ P} := by
  intro x hx y hy a b ha hb hab
  have hz : a • x + b • y ∈ s := hs hx.1 hy.1 ha hb hab
  refine ⟨hz, ?_⟩
  let t := (K (a • x + b • y))⁻¹ *ᵥ v (a • x + b • y)
  rw [← schur_attained (hK _ hz) (v _)]
  change schurObjective (K (a • x + b • y)) (v (a • x + b • y)) t ≤ P
  have hlin : schurObjective (K (a • x + b • y)) (v (a • x + b • y)) t =
      a * schurObjective (K x) (v x) t + b * schurObjective (K y) (v y) t := by
    simp only [schurObjective, map_add, map_smul, add_dotProduct, smul_dotProduct,
      add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  rw [hlin]
  have h₁ := mul_le_mul_of_nonneg_left ((schur_objective_le (hK x hx.1) _ t).trans hx.2) ha
  have h₂ := mul_le_mul_of_nonneg_left ((schur_objective_le (hK y hy.1) _ t).trans hy.2) hb
  calc
    _ ≤ a*P + b*P := add_le_add h₁ h₂
    _ = P := by rw [← add_mul, hab, one_mul]

theorem schur_cap_from_vertices {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (K : E →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (v : E →ₗ[ℝ] (Fin n → ℝ))
    {vertices : Set E} {s : Set E} (hs : Convex ℝ s)
    (hK : ∀ x ∈ s, (K x).PosDef) (P : ℝ)
    (hv : ∀ x ∈ vertices, x ∈ s ∧ schurValue (K x) (v x) ≤ P)
    {w : E} (hw : w ∈ convexHull ℝ vertices) : schurValue (K w) (v w) ≤ P :=
  (convexHull_min hv (schur_sublevel_convex K v hs hK P) hw).2

theorem schur_block_domain_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (K : E →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    Convex ℝ {x | (K x).PosDef} := by
  intro x hx y hy a b ha hb hab
  change (K (a • x + b • y)).PosDef
  rw [map_add, map_smul, map_smul]
  by_cases h : a = 0
  · have hb' : b = 1 := by linarith
    simpa [h, hb'] using hy
  · exact (Matrix.PosDef.smul hx (lt_of_le_of_ne ha (Ne.symm h))).add_posSemidef
      (Matrix.PosSemidef.smul (Matrix.PosDef.posSemidef hy) hb)

/-- Checking a finite rectangular box only requires its vertices. -/
theorem rectangular_schur_cap {ι : Type*} [Finite ι] {n : ℕ}
    (K : (ι → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (v : (ι → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (l u : ι → ℝ) (P : ℝ)
    (hvert : ∀ x, (∀ i, x i = l i ∨ x i = u i) →
      (K x).PosDef ∧ schurValue (K x) (v x) ≤ P) :
    ∀ x, (∀ i, x i ∈ Icc (l i) (u i)) →
      (K x).PosDef ∧ schurValue (K x) (v x) ≤ P := by
  intro x hx
  let vertices := Set.univ.pi (fun i => ({l i,u i} : Set ℝ))
  have hbox : x ∈ convexHull ℝ vertices := by
    apply mem_convexHull_pi
    intro i _
    rw [convexHull_pair]
    exact Icc_subset_segment (hx i)
  apply (convexHull_min _ (schur_sublevel_convex K v
    (schur_block_domain_convex K) (fun _ hx' => hx') P)) hbox
  intro y hy
  apply hvert
  intro i
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hy i (Set.mem_univ _)

#print axioms rectangular_schur_cap

/-- The Schur expression equals the total amplitudes when the moment
increments come from a square n-mode evaluation system. -/
theorem schur_factorization {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n → ℝ) (hK : (Bᵀ * diagonal a * B).PosDef) :
    schurValue (Bᵀ * diagonal a * B) (Bᵀ *ᵥ a) = ∑ i, a i := by
  let K := Bᵀ * diagonal a * B
  have hKdet : K.det ≠ 0 := (isUnit_iff_ne_zero.mp (det_unit_of_posDef hK))
  have hBdet : IsUnit B.det := isUnit_iff_ne_zero.mpr (by
    intro hz
    exact hKdet (by simp [K, det_mul, hz]))
  let ones : Fin n → ℝ := fun _ => 1
  let c := B⁻¹ *ᵥ ones
  have hc : B *ᵥ c = ones := by
    dsimp only [c]
    rw [mulVec_mulVec, mul_nonsing_inv _ hBdet, one_mulVec]
  have hDa : diagonal a *ᵥ ones = a := by
    funext i
    simp [mulVec_diagonal, ones]
  have hsolve : K *ᵥ c = Bᵀ *ᵥ a := by
    simp only [K, ← mulVec_mulVec, hc, hDa]
  have hsol : K⁻¹ *ᵥ (Bᵀ *ᵥ a) = c := by
    rw [← hsolve, mulVec_mulVec, nonsing_inv_mul _ (det_unit_of_posDef hK), one_mulVec]
  change ((Bᵀ *ᵥ a) ⬝ᵥ (K⁻¹ *ᵥ (Bᵀ *ᵥ a))) = _
  rw [hsol, dotProduct_comm, dotProduct_transpose_mulVec, hc]
  simp [dotProduct, ones]

#print axioms schur_attained
#print axioms schur_objective_le
#print axioms schur_cap_from_vertices
#print axioms schur_factorization

end
end Calipse
