import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Calipse

open Matrix

def sym2 (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, c]

def momentMatrix3 (a b c d e : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a, b, c; b, c, d; c, d, e]

theorem sym2_posDef {a b c : ℝ} (ha : 0 < a) (hm : 0 < a*c - b*b) :
    (sym2 a b c).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · apply isHermitian_iff_isSymm.mpr
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro v hv
    let x := v 0
    let y := v 1
    have hform : v ⬝ᵥ (sym2 a b c *ᵥ v) =
        a*x^2 + 2*b*x*y + c*y^2 := by
      simp [sym2, dotProduct, mulVec, Fin.sum_univ_two, x, y]
      ring
    simp only [star_trivial, hform]
    have hid : a * (a*x^2 + 2*b*x*y + c*y^2) = (a*x+b*y)^2 + (a*c-b*b)*y^2 := by ring
    have hpos : 0 < (a*x+b*y)^2 + (a*c-b*b)*y^2 := by
      by_cases hy : y = 0
      · have hx : x ≠ 0 := by
          intro hx
          apply hv
          funext i
          fin_cases i
          · exact hx
          · exact hy
        simpa [hy] using (sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx))
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hm (sq_pos_of_ne_zero hy))
    rw [← hid] at hpos
    exact pos_of_mul_pos_right hpos ha.le

theorem momentMatrix3_posDef {a b c d e : ℝ} (ha : 0 < a)
    (hm : 0 < a*c-b*b) (hd : 0 < a*c*e + b*d*c + c*b*d - c*c*c - b*b*e - a*d*d) :
    (momentMatrix3 a b c d e).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · apply isHermitian_iff_isSymm.mpr
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro v hv
    let x := v 0
    let y := v 1
    let z := v 2
    let m := a*c-b*b
    let D := a*c*e + b*d*c + c*b*d - c*c*c - b*b*e - a*d*d
    have hform : v ⬝ᵥ (momentMatrix3 a b c d e *ᵥ v) =
        a*x^2 + 2*b*x*y + 2*c*x*z + c*y^2 + 2*d*y*z + e*z^2 := by
      simp [momentMatrix3, dotProduct, mulVec, Fin.sum_univ_three, x, y, z]
      ring
    simp only [star_trivial, hform]
    have hid : a*m*(a*x^2 + 2*b*x*y + 2*c*x*z + c*y^2 + 2*d*y*z + e*z^2) =
        m * (a*x+b*y+c*z)^2 + (m*y+(a*d-b*c)*z)^2 + a*D*z^2 := by
      dsimp [m, D]
      ring
    have hpos : 0 < m * (a*x+b*y+c*z)^2 + (m*y+(a*d-b*c)*z)^2 + a*D*z^2 := by
      by_cases hz : z = 0
      · by_cases hy : y = 0
        · have hx : x ≠ 0 := by
            intro hx
            apply hv
            funext i
            fin_cases i
            · exact hx
            · exact hy
            · exact hz
          simpa [hy, hz] using (mul_pos hm (sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx)))
        · simp only [hz, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
          exact add_pos_of_nonneg_of_pos (mul_nonneg hm.le (sq_nonneg _))
            (sq_pos_of_ne_zero (mul_ne_zero hm.ne' hy))
      · exact add_pos_of_nonneg_of_pos
          (add_nonneg (mul_nonneg hm.le (sq_nonneg _)) (sq_nonneg _))
          (mul_pos (mul_pos ha hd) (sq_pos_of_ne_zero hz))
    rw [← hid] at hpos
    exact pos_of_mul_pos_right hpos (mul_nonneg ha.le hm.le)

#print axioms sym2_posDef
#print axioms momentMatrix3_posDef

end Calipse
