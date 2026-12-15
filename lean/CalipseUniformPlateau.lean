import CalipseSchur
import CalipseUniformRival

/-! Identification of the plateau from the actual uniform-grid readings. -/
namespace Calipse

open Matrix

noncomputable section

def uniformStep {n : ℕ} (a x : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ i, a i * (1-(x i)^j)

def increments (f : ℕ → ℝ) (j : ℕ) : ℝ := f (j+1) - f j

def plateauBlock (n : ℕ) (f : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => increments f (i.val+j.val) - increments f (i.val+j.val+1)

def plateauVector (n : ℕ) (f : ℕ → ℝ) : Fin n → ℝ := fun i => increments f i.val

def modeEvaluation {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (1-x i)*(x i)^j.val

theorem uniform_increment {n : ℕ} (a x : Fin n → ℝ) (j : ℕ) :
    increments (uniformStep a x) j = ∑ i, a i * ((1-x i)*(x i)^j) := by
  simp only [increments, uniformStep, ← Finset.sum_sub_distrib, pow_succ]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem plateau_vector_factor {n : ℕ} (a x : Fin n → ℝ) :
    plateauVector n (uniformStep a x) = (modeEvaluation x)ᵀ *ᵥ a := by
  ext i
  simp only [plateauVector, uniform_increment, mulVec, dotProduct, transpose_apply, modeEvaluation]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem plateau_block_factor {n : ℕ} (a x : Fin n → ℝ) :
    plateauBlock n (uniformStep a x) = (modeEvaluation x)ᵀ * diagonal a * modeEvaluation x := by
  ext i j
  simp only [plateauBlock, uniform_increment, ← Finset.sum_sub_distrib,
    Matrix.mul_apply (M := ((modeEvaluation x)ᵀ * diagonal a)),
    Matrix.mul_diagonal, transpose_apply, modeEvaluation, pow_add, pow_one]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- This conclusion also covers repeated, invisible, or zero-amplitude
parameter tuples whenever the observed Schur block is positive definite. -/
theorem plateau_from_matching_readings {n : ℕ} (a x : Fin n → ℝ)
    (hK : (plateauBlock n (uniformStep a x)).PosDef) :
    schurValue (plateauBlock n (uniformStep a x)) (plateauVector n (uniformStep a x)) =
      ∑ i, a i := by
  rw [plateau_block_factor, plateau_vector_factor]
  exact schur_factorization _ _ (plateau_block_factor a x ▸ hK)

/-- The agreement hypothesis is on the readings through 2n, including the
common zero at time zero. No equality of the model parameter tuples is needed. -/
theorem matching_plateaus_equal {n : ℕ} (a x b y : Fin n → ℝ)
    (hmatch : ∀ j ≤ 2*n, uniformStep a x j = uniformStep b y j)
    (hK : (plateauBlock n (uniformStep a x)).PosDef) : (∑ i, a i) = ∑ i, b i := by
  have hD (j : ℕ) (hj : j+1 ≤ 2*n) :
      increments (uniformStep a x) j = increments (uniformStep b y) j := by
    unfold increments
    rw [hmatch _ hj, hmatch _ (by omega)]
  have heK : plateauBlock n (uniformStep a x) = plateauBlock n (uniformStep b y) := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    unfold plateauBlock
    rw [hD _ (by omega), hD _ (by omega)]
  have hev : plateauVector n (uniformStep a x) = plateauVector n (uniformStep b y) := by
    ext i
    have hi := i.isLt
    exact hD _ (by omega)
  rw [← plateau_from_matching_readings a x hK, heK, hev,
    plateau_from_matching_readings b y (heK ▸ hK)]

/-- The last absolute reading bounds the plateau from below, including
the limit of an invisible zero-rate mode. -/
theorem uniform_step_le_plateau {n : ℕ} (a x : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, 0 ≤ x i) (j : ℕ) :
    uniformStep a x j ≤ ∑ i, a i := by
  unfold uniformStep
  apply Finset.sum_le_sum
  intro i _
  calc
    a i * (1-(x i)^j) ≤ a i * 1 :=
      mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg (hx i) _)) (ha i)
    _ = _ := mul_one _

#print axioms uniform_step_le_plateau
#print axioms plateau_block_factor
#print axioms plateau_from_matching_readings
#print axioms matching_plateaus_equal

end
end Calipse
