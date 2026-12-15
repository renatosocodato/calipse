import CalipseUniformPlateau
import Mathlib.Algebra.Polynomial.BigOperators

/-! The quadrature endpoint mass is the minimum squared polynomial norm. -/
namespace Calipse

open Finset MeasureTheory Polynomial RivalExclusion
noncomputable section

private theorem matching_moment_form (μ : Measure TargetPositivity.UnitInterval)
    (S : Finset ℝ) (w : ℝ → ℝ) (r : ℝ) (m : ℕ)
    (hmatch : ∀ j ≤ m, TargetPositivity.moment μ j = r + ∑ x ∈ S, w x*x^j)
    (p : ℝ[X]) (hp : p.natDegree ≤ m) :
    momentForm (TargetPositivity.moment μ) p =
      r * p.eval 1 + ∑ x ∈ S, w x * p.eval x := by
  classical
  have he := p.as_sum_range' (m+1) (by omega)
  conv_lhs => rw [he]
  conv_rhs => rw [he]
  simp only [map_sum, momentForm_monomial, eval_finsetSum, eval_monomial, one_pow, mul_one]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := S), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hmatch j (by have := Finset.mem_range.mp hj; omega), mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro x _
    ring

/-- This conclusion applies to the plateau of any matching n-node rival
in the interior, through equality of its first 2n moments after adding
the missing mass at x=1. -/
theorem plateau_gap_variational {n : ℕ} (μ : Measure TargetPositivity.UnitInterval)
    [IsProbabilityMeasure μ] {S : Finset ℝ} {w : ℝ → ℝ} {p : ℝ}
    (hcard : S.card ≤ n) (hw : ∀ x ∈ S, 0 ≤ w x) (hx : ∀ x ∈ S, x < 1)
    (hmass : (∑ x ∈ S,w x) = p)
    (hstep : ∀ j ≤ 2*n, 1 - TargetPositivity.moment μ j =
      ∑ x ∈ S, w x*(1-x^j)) :
    IsLeast {q : ℝ | ∃ r : ℝ[X], r.natDegree ≤ n ∧ r.eval 1 = 1 ∧
      (∫ x, (r.eval (x : ℝ))^2 ∂μ) = q} (1-p) := by
  classical
  have hmatch (j : ℕ) (hj : j ≤ 2*n) :
      TargetPositivity.moment μ j = (1-p) + ∑ x ∈ S, w x*x^j := by
    have hh := hstep j hj
    simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,hmass] at hh
    linarith
  have hquad (r : ℝ[X]) (h : r.natDegree ≤ n) :
      (∫ x, (r.eval (x : ℝ))^2 ∂μ) =
        (1-p)*(r.eval 1)^2 + ∑ x ∈ S, w x*(r.eval x)^2 := by
    have hp : (r^2).natDegree ≤ 2*n := (natDegree_pow_le ..).trans (by omega)
    simpa only [TargetPositivity.momentForm_integral,eval_pow] using
      matching_moment_form μ S w (1-p) (2*n) hmatch (r^2) hp
  let R : ℝ[X] := ∏ x ∈ S, (X-C x)
  have hR : 0 < R.eval 1 := by
    unfold R
    rw [eval_prod]
    exact Finset.prod_pos (fun x hx' => by simpa using sub_pos.mpr (hx x hx'))
  let r : ℝ[X] := C (R.eval 1)⁻¹ * R
  have hr : r.natDegree ≤ n := by
    have hRdeg : R.natDegree ≤ S.card := by
      unfold R
      exact (natDegree_prod_le (s := S) (f := fun x => X-C x)).trans (by simp)
    change (C (R.eval 1)⁻¹ * R).natDegree ≤ n
    exact natDegree_mul_le.trans (by simpa using hRdeg.trans hcard)
  have h1 : r.eval 1 = 1 := by simp [r, hR.ne']
  have hroot (x : ℝ) (hx' : x ∈ S) : r.eval x = 0 := by
    have hz : R.eval x = 0 := by
      unfold R
      rw [eval_prod]
      exact Finset.prod_eq_zero hx' (by simp)
    simp [r,hz]
  constructor
  · refine ⟨r,hr,h1,?_⟩
    rw [hquad r hr,h1]
    simp only [one_pow,mul_one,add_eq_left]
    exact Finset.sum_eq_zero (fun x hx' => by rw [hroot x hx',zero_pow (by decide),mul_zero])
  · rintro b ⟨z,hz,hz1,he⟩
    rw [← he,hquad z hz,hz1,one_pow,mul_one]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun x hx' =>
      mul_nonneg (hw x hx') (sq_nonneg _))

#print axioms plateau_gap_variational

end
end Calipse
