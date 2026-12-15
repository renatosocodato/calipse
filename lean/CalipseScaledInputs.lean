import CaputoExpBound
import CaputoErfIdentity
import CaputoPiBound
import CaputoRational

/-! Rational propagation from the integral-defined half-order response to
the acquisition times used in the three calibration curves. -/
namespace Calipse

open CaputoRational CaputoErfBound CaputoErfIdentity
noncomputable section

def scaledStep (q : ℝ) : ℝ := 1 - Real.exp q * (1 - erf (Real.sqrt q))

def expRationalLower (q : ℚ) (N : ℕ) : ℚ :=
  ∑ j ∈ Finset.range N, q^j / (j.factorial : ℚ)

def expRationalUpper (q : ℚ) (N : ℕ) : ℚ :=
  expRationalLower q N + (q^N/(N.factorial : ℚ))/(1-q/((N : ℚ)+1))

private theorem rational_exp_bounds (q : ℚ) (N : ℕ) (hq : 0 ≤ q)
    (hN : q < (N : ℚ) + 1) :
    (expRationalLower q N : ℝ) ≤ Real.exp (q : ℝ) ∧
      Real.exp (q : ℝ) ≤ (expRationalUpper q N : ℝ) := by
  have hr : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  have hNr : (q : ℝ) < (N : ℝ)+1 := by exact_mod_cast hN
  simpa only [expRationalLower, expRationalUpper, Rat.cast_sum, Rat.cast_add, Rat.cast_sub,
    Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using
    (CaputoExpBound.exp_taylor_enclosure N (q : ℝ) hr hNr)

def factorBounds (q lo hi : ℚ) : Prop :=
  0 ≤ lo ∧
  lo^2 * (3141592653589793238462644 / 1000000000000000000000000 : ℚ) ≤ 4*q ∧
  4*q ≤ hi^2 * (3141592653589793238462643 / 1000000000000000000000000 : ℚ) ∧
  0 ≤ hi

private theorem factor_bounds_at (q lo hi : ℚ) (hq : 0 ≤ q) (h : factorBounds q lo hi) :
    (lo : ℝ) ≤ 2*Real.sqrt (q : ℝ)/Real.sqrt Real.pi ∧
      2*Real.sqrt (q : ℝ)/Real.sqrt Real.pi ≤ (hi : ℝ) := by
  obtain ⟨hl, hlo, hhi, hh⟩ := h
  have hlr : (0 : ℝ) ≤ lo := by exact_mod_cast hl
  have hhr : (0 : ℝ) ≤ hi := by exact_mod_cast hh
  have hqr : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hlor : (lo : ℝ)^2 * (3141592653589793238462644 / 1000000000000000000000000 : ℝ)
      ≤ 4*(q : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hlo
    simpa only [Rat.cast_pow, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using h
  have hhir : 4*(q : ℝ) ≤ (hi : ℝ)^2 *
      (3141592653589793238462643 / 1000000000000000000000000 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hhi
    simpa only [Rat.cast_pow, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using h
  let f := 2*Real.sqrt (q : ℝ)/Real.sqrt Real.pi
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hsq : f^2 * Real.pi = 4*(q : ℝ) := by
    dsimp [f]
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le, mul_pow, Real.sq_sqrt hqr,
      div_mul_cancel₀ _ Real.pi_pos.ne']
    ring
  obtain ⟨hπL,hπU⟩ := CaputoPiBound.pi_decimal_24
  refine ⟨(sq_le_sq₀ hlr hf).mp ((mul_le_mul_iff_left₀ Real.pi_pos).mp ?_),
    (sq_le_sq₀ hf hhr).mp ((mul_le_mul_iff_left₀ Real.pi_pos).mp ?_)⟩
  · rw [hsq]
    exact (mul_le_mul_of_nonneg_left hπU (sq_nonneg _)).trans hlor
  · rw [hsq]
    exact hhir.trans (mul_le_mul_of_nonneg_left hπL (sq_nonneg _))

private def factorAt (q lo hi : ℚ) (hq : 0 ≤ q) (h : factorBounds q lo hi) : Enclosed :=
  ⟨_, lo, hi, (factor_bounds_at q lo hi hq h).1, (factor_bounds_at q lo hi hq h).2⟩

private def expAt (q : ℚ) (N : ℕ) (hq : 0 ≤ q) (hN : q < (N : ℚ)+1) : Enclosed :=
  ⟨Real.exp (q : ℝ), expRationalLower q N, expRationalUpper q N,
    (rational_exp_bounds q N hq hN).1, (rational_exp_bounds q N hq hN).2⟩

private def seriesAt (q : ℚ) (N : ℕ) (hq : 0 ≤ q)
    (hN : q < (N : ℚ)+1) (hEven : Even N) : Enclosed := by
  have hNr : (q : ℝ) ≤ (N : ℝ)+1 := by exact_mod_cast hN.le
  have h := scalar_series_bounds (j := q) (N := N) hq hNr hEven
  exact ⟨scalarSeriesAt q, partialSumAt q N, partialSumAt q (N+1), h.1, h.2⟩

/-- Enclosure of the integral-defined error function at a rational squared
argument. The lower and upper endpoints use exact arithmetic. -/
def erfInterval (q lo hi : ℚ) (N : ℕ) (hq : 0 ≤ q)
    (hN : q < (N : ℚ)+1) (hEven : Even N) (hf : factorBounds q lo hi) : Enclosed :=
  factorAt q lo hi hq hf * seriesAt q N hq hN hEven

theorem erf_interval_value (q lo hi : ℚ) (N : ℕ) (hq : 0 ≤ q)
    (hN : q < (N : ℚ)+1) (hEven : Even N) (hf : factorBounds q lo hi) :
    (erfInterval q lo hi N hq hN hEven hf).val = erf (Real.sqrt (q : ℝ)) := by
  have hqr : (0 : ℝ) ≤ q := by exact_mod_cast hq
  simp only [erfInterval, val_mul, erf_sqrt_real _ hqr, factorAt, seriesAt]

lemma erf_interval_lo (q lo hi : ℚ) (N : ℕ) (hq : 0 ≤ q)
    (hN : q < (N : ℚ)+1) (hEven : Even N) (hf : factorBounds q lo hi) :
    (erfInterval q lo hi N hq hN hEven hf).lo =
      min (min (lo * partialSumAt q N) (lo * partialSumAt q (N+1)))
        (min (hi * partialSumAt q N) (hi * partialSumAt q (N+1))) := rfl

lemma erf_interval_hi (q lo hi : ℚ) (N : ℕ) (hq : 0 ≤ q)
    (hN : q < (N : ℚ)+1) (hEven : Even N) (hf : factorBounds q lo hi) :
    (erfInterval q lo hi N hq hN hEven hf).hi =
      max (max (lo * partialSumAt q N) (lo * partialSumAt q (N+1)))
        (max (hi * partialSumAt q N) (hi * partialSumAt q (N+1))) := rfl

/-- Proof-carrying rational enclosure of the physical response at a rational
squared step scale. Its endpoints are computed by exact arithmetic. -/
def scaledStepInterval (q lo hi : ℚ) (N : ℕ) (hq : 0 ≤ q)
    (hN : q < (N : ℚ)+1) (hEven : Even N) (hf : factorBounds q lo hi) : Enclosed :=
  exactValue 1 - expAt q N hq hN *
    (exactValue 1 - factorAt q lo hi hq hf * seriesAt q N hq hN hEven)

theorem scaled_step_interval_value (q lo hi : ℚ) (N : ℕ) (hq : 0 ≤ q)
    (hN : q < (N : ℚ)+1) (hEven : Even N) (hf : factorBounds q lo hi) :
    (scaledStepInterval q lo hi N hq hN hEven hf).val = scaledStep q := by
  have hqr : (0 : ℝ) ≤ q := by exact_mod_cast hq
  simp only [scaledStepInterval, val_sub, val_mul, scaledStep, erf_sqrt_real _ hqr,
    exactValue, expAt, factorAt, seriesAt, Rat.cast_one]

structure ScaledReadout where
  q : ℚ
  factorLower : ℚ
  factorUpper : ℚ
  lower : ℚ
  upper : ℚ

/-- Distinct squared step scales at reading indices 1 through 4 for
κ in {1/2,1,2}. Decimal endpoints are exact rational indices. -/
def scaledReadouts : Fin 10 → ScaledReadout := ![
  ⟨1/4, 0.5641895835477562869480, 0.5641895835477562869481, 0.3843096558070, 0.3843096558071⟩,
  ⟨1/2, 0.7978845608028653558798, 0.7978845608028653558799, 0.4768434162697, 0.4768434162698⟩,
  ⟨3/4, 0.9772050238058398431727, 0.9772050238058398431728, 0.5328387231497, 0.5328387231498⟩,
  ⟨1, 1.1283791670955125738961, 1.1283791670955125738962, 0.5724164238441, 0.5724164238442⟩,
  ⟨2, 1.5957691216057307117597, 1.5957691216057307117598, 0.6637959975536, 0.6637959975537⟩,
  ⟨3, 1.9544100476116796863455, 1.9544100476116796863456, 0.7126587504665, 0.7126587504666⟩,
  ⟨4, 2.2567583341910251477923, 2.2567583341910251477924, 0.7446043236894, 0.7446043236895⟩,
  ⟨8, 3.1915382432114614235195, 3.1915382432114614235196, 0.8111787173960, 0.8111787173961⟩,
  ⟨12, 3.9088200952233593726910, 3.9088200952233593726911, 0.8432090309962, 0.8432090309963⟩,
  ⟨16, 4.5135166683820502955846, 4.5135166683820502955847, 0.8630005423749, 0.8630005423750⟩]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem scaled_readout_certificate (i : Fin 10) :
    let row := scaledReadouts i
    (row.lower : ℝ) ≤ scaledStep (row.q : ℝ) ∧
      scaledStep (row.q : ℝ) ≤ (row.upper : ℝ) := by
  let row := scaledReadouts i
  have hq : 0 ≤ row.q := by fin_cases i <;> decide +kernel
  have hN : row.q < ((100 : ℕ) : ℚ) + 1 := by fin_cases i <;> decide +kernel
  have hf : factorBounds row.q row.factorLower row.factorUpper := by
    unfold factorBounds
    fin_cases i <;> decide +kernel
  let E := scaledStepInterval row.q row.factorLower row.factorUpper 100 hq hN (by decide) hf
  have hEq : E.val = scaledStep row.q :=
    scaled_step_interval_value row.q row.factorLower row.factorUpper 100 hq hN _ hf
  change _ ≤ scaledStep row.q ∧ scaledStep row.q ≤ _
  rw [← hEq]
  have hLo : row.lower ≤ E.lo := by
    fin_cases i <;> simp only [E, scaledStepInterval, lo_sub, hi_sub, lo_mul, hi_mul,
      exactValue, expAt, factorAt, seriesAt] <;> decide +kernel
  have hHi : E.hi ≤ row.upper := by
    fin_cases i <;> simp only [E, scaledStepInterval, lo_sub, hi_sub, lo_mul, hi_mul,
      exactValue, expAt, factorAt, seriesAt] <;> decide +kernel
  exact ⟨(by exact_mod_cast hLo : (row.lower : ℝ) ≤ E.lo).trans E.lower,
    E.upper.trans (by exact_mod_cast hHi)⟩

#print axioms scaled_readout_certificate

#print axioms scaled_step_interval_value

end
end Calipse
