import Mathlib.Analysis.SpecificLimits.Normed

/-! # The signed remainder in the scalar error-function series -/

namespace CaputoErfBound

open scoped BigOperators

private noncomputable def magnitude (j : ℝ) (i : ℕ) : ℝ :=
  (j^i / (i.factorial : ℝ)) / (2*(i : ℝ)+1)

/-- Scalar power series occurring after factoring 2 sqrt(j)/sqrt(pi). -/
noncomputable def scalarSeriesAt (j : ℝ) : ℝ :=
  ∑' i : ℕ, (-1 : ℝ)^i * magnitude j i

noncomputable def scalarSeries (j : ℕ) : ℝ := scalarSeriesAt (j : ℝ)

/-- Sum through index count−1, using exact rational coefficients. -/
def partialSumAt (j : ℚ) (count : ℕ) : ℚ :=
  ∑ i ∈ Finset.range count, (-j)^i / ((i.factorial : ℚ)*(2*(i : ℚ)+1))

def partialSum (j count : ℕ) : ℚ := partialSumAt j count

private theorem summable_magnitude {j : ℝ} (hj : 0 ≤ j) : Summable (magnitude j) := by
  refine (Real.summable_pow_div_factorial j).of_norm_bounded fun i => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ magnitude j i by unfold magnitude; positivity)]
  apply div_le_self (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) i]

private theorem decreasing_tail {j : ℝ} {N : ℕ} (hj : 0 ≤ j)
    (hjN : j ≤ (N : ℝ)+1) : Antitone (fun i : ℕ => magnitude j (i+N)) := by
  apply antitone_nat_of_succ_le
  intro k
  let m := k+N
  rw [show k+1+N = m+1 by dsimp [m]; omega]
  change magnitude j (m+1) ≤ magnitude j m
  unfold magnitude
  apply div_le_div₀ (by positivity) _ (by positivity) (by push_cast; linarith)
  rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, ← div_mul_div_comm, Nat.cast_succ]
  apply mul_le_of_le_one_left (by positivity)
  apply (div_le_one (by positivity : (0:ℝ) < (m:ℝ)+1)).mpr
  exact hjN.trans (by dsimp [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])

private theorem cast_partial (j : ℚ) (count : ℕ) :
    (partialSumAt j count : ℝ) =
      ∑ i ∈ Finset.range count, (-1 : ℝ)^i * magnitude (j : ℝ) i := by
  unfold partialSumAt magnitude
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [show -(j : ℝ) = -1 * (j : ℝ) by simp, mul_pow]
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

/-- At every even cutoff in the decreasing tail, the two adjacent rational
partial sums enclose the real scalar integral. -/
theorem scalar_series_bounds {j : ℚ} {N : ℕ}
    (hj : 0 ≤ j) (hjN : (j : ℝ) ≤ (N : ℝ)+1) (hN : Even N) :
    (partialSumAt j N : ℝ) ≤ scalarSeriesAt (j : ℝ) ∧
      scalarSeriesAt (j : ℝ) ≤ (partialSumAt j (N+1) : ℝ) := by
  have hjr : 0 ≤ (j : ℝ) := by exact_mod_cast hj
  let t (i : ℕ) := magnitude (j : ℝ) (i+N)
  let tail := ∑' i : ℕ, (-1 : ℝ)^i * t i
  have hs := summable_magnitude hjr
  have hts : Summable t := (summable_nat_add_iff N).mpr hs
  have hd : Antitone t := decreasing_tail hjr hjN
  have hlow : 0 ≤ tail := by
    simpa [tail] using hd.alternating_series_le_tendsto hts.tendsto_alternating_series_tsum 0
  have hhigh : tail ≤ magnitude (j : ℝ) N := by
    simpa [tail, t] using hd.tendsto_le_alternating_series hts.tendsto_alternating_series_tsum 0
  have he : (-1:ℝ)^N = 1 := by rw [hN.neg_pow, one_pow]
  have hsplit : (partialSumAt j N : ℝ) + tail = scalarSeriesAt (j : ℝ) := by
    rw [cast_partial]
    simpa [tail, t, scalarSeriesAt, pow_add, he] using hs.alternating.sum_add_tsum_nat_add N
  have hnext : (partialSumAt j (N+1) : ℝ) = (partialSumAt j N : ℝ) + magnitude (j : ℝ) N := by
    rw [cast_partial, cast_partial, Finset.sum_range_succ, he, one_mul]
  rw [← hsplit, hnext]
  exact ⟨le_add_of_nonneg_right hlow, add_le_add_right hhigh _⟩

theorem five_sample_series_bounds {j : ℕ} (hj : j ≤ 5) :
    (partialSum j 80 : ℝ) ≤ scalarSeries j ∧ scalarSeries j ≤ (partialSum j 81 : ℝ) := by
  have hle : (j : ℝ) ≤ (80 : ℕ) + 1 := by exact_mod_cast (show j ≤ 80+1 by omega)
  simpa only [partialSum, scalarSeries, Rat.cast_natCast] using
    scalar_series_bounds (j := (j : ℚ)) (N := 80) (by positivity)
      (by simpa only [Rat.cast_natCast] using hle) (by decide)

#print axioms scalar_series_bounds
#print axioms five_sample_series_bounds

end CaputoErfBound
