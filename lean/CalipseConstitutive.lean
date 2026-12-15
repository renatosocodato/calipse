import CalipseSpectralLaw
import Mathlib.MeasureTheory.Integral.Gamma

/-! The normalized half-order Kelvin–Voigt transfer equation. The transform
is checked on s>1, an open half-line in its convergence domain. -/
namespace Calipse

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

def relaxationPart (q : ℝ) : ℝ :=
  Real.exp q * (1-CaputoErfIdentity.erf (Real.sqrt q))

private theorem relaxation_bound {q : ℝ} (hq : 0 < q) :
    relaxationPart q ∈ Icc (0 : ℝ) 1 := by
  let f (x : Icc (0 : ℝ) 1) := 1-(x : ℝ)^q
  have hc : Continuous f :=
    continuous_const.sub ((Real.continuous_rpow_const hq.le).comp continuous_subtype_val)
  have hi : Integrable f (halfOrderLaw 1) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL : 0 ≤ ∫ x, f x ∂halfOrderLaw 1 :=
    integral_nonneg (fun x => sub_nonneg.mpr (Real.rpow_le_one x.2.1 x.2.2 hq.le))
  have hU : (∫ x, f x ∂halfOrderLaw 1) ≤ 1 := by
    have hh := integral_mono hi (integrable_const (1 : ℝ))
      (fun x => sub_le_self _ (Real.rpow_nonneg x.2.1 _))
    simpa using hh
  have h := half_order_mean_from_measure 1 q hq
  change (∫ x, f x ∂halfOrderLaw 1) = _ at h
  rw [one_pow,one_mul] at h
  rw [h] at hL hU
  change 0 ≤ 1-relaxationPart q at hL
  change 1-relaxationPart q ≤ 1 at hU
  exact ⟨by linarith,by linarith⟩

private theorem relaxation_hasDerivAt {q : ℝ} (hq : 0 < q) :
    HasDerivAt relaxationPart
      (relaxationPart q - (Real.sqrt Real.pi * Real.sqrt q)⁻¹) q := by
  have h := (hasDerivAt_id q).exp.mul
    (((erf_derivative (Real.sqrt q)).comp q (Real.hasDerivAt_sqrt hq.ne')).const_sub 1)
  have hπ := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq' := (Real.sqrt_pos.mpr hq).ne'
  have hE : Real.exp q * Real.exp (-q) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hd : Real.exp q*1*(1-CaputoErfIdentity.erf (Real.sqrt q)) +
      Real.exp q * (-(2/Real.sqrt Real.pi*Real.exp (-(Real.sqrt q)^2)*(1/(2*Real.sqrt q)))) =
      relaxationPart q - (Real.sqrt Real.pi*Real.sqrt q)⁻¹ := by
    rw [Real.sq_sqrt hq.le]
    unfold relaxationPart
    have ht : Real.exp q * (-(2/Real.sqrt Real.pi*Real.exp (-q)*(1/(2*Real.sqrt q)))) =
        -(Real.exp q * Real.exp (-q)) * (Real.sqrt Real.pi*Real.sqrt q)⁻¹ := by
      field_simp [hπ,hq']
    rw [ht,hE]
    ring
  have hh := h.congr_of_eventuallyEq (f := relaxationPart)
    (Filter.Eventually.of_forall (fun _ => rfl))
  simpa only [id_eq,Function.comp_apply,hd] using hh

private theorem relaxation_continuous : Continuous relaxationPart := by
  have h : Continuous CaputoErfIdentity.erf :=
    continuous_iff_continuousAt.mpr fun x => (erf_derivative x).continuousAt
  exact Real.continuous_exp.mul (continuous_const.sub (h.comp Real.continuous_sqrt))

private theorem half_power_laplace {s : ℝ} (hs : 0 < s) :
    (∫ q in Ioi (0 : ℝ), Real.exp (-s*q)*(Real.sqrt Real.pi*Real.sqrt q)⁻¹) =
      (Real.sqrt s)⁻¹ := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (q := (-1/2 : ℝ))
    (by norm_num) (by norm_num) hs
  have hh : (∫ q in Ioi (0 : ℝ), q^(-1/2 : ℝ)*Real.exp (-s*q)) =
      (Real.sqrt s)⁻¹*Real.sqrt Real.pi := by
    norm_num [Real.rpow_one] at h
    simpa only [Real.Gamma_one_half_eq,show (-1/2 : ℝ) = -(1/2) by ring,
      Real.rpow_neg hs.le,← Real.sqrt_eq_rpow,one_mul,mul_one,neg_mul] using h
  calc
    _ = (Real.sqrt Real.pi)⁻¹ * (∫ q in Ioi (0 : ℝ), q^(-1/2 : ℝ)*Real.exp (-s*q)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro q hq
      have hq' : 0 ≤ q := le_of_lt hq
      simp only [show (-1/2 : ℝ) = -(1/2) by ring,Real.rpow_neg hq',← Real.sqrt_eq_rpow,mul_inv_rev]
      ring
    _ = _ := by
      rw [hh]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

private theorem laplace_factor_integrable {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun q => Real.exp (-s*q)*(Real.sqrt Real.pi*Real.sqrt q)⁻¹) (Ioi 0) := by
  have hh := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (-1/2 : ℝ))
    (by norm_num) (by norm_num) hs).const_mul ((Real.sqrt Real.pi)⁻¹)
  apply (integrableOn_congr_fun _ measurableSet_Ioi).mp hh
  intro q hq
  have hq' : 0 ≤ q := le_of_lt hq
  simp only [Real.rpow_one,show (-1/2 : ℝ) = -(1/2) by ring,Real.rpow_neg hq',
    ← Real.sqrt_eq_rpow,mul_inv_rev]
  ring

private theorem relaxation_transform {s : ℝ} (hs : 1 < s) :
    (∫ q in Ioi (0 : ℝ), Real.exp (-s*q)*relaxationPart q) =
      1/(Real.sqrt s*(1+Real.sqrt s)) := by
  have hs0 : 0 < s := by linarith
  let f (q : ℝ) := Real.exp (-s*q)*relaxationPart q
  let D (q : ℝ) := (1-s)*f q - Real.exp (-s*q)*(Real.sqrt Real.pi*Real.sqrt q)⁻¹
  have hint : IntegrableOn (fun q => Real.exp (-s*q)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith : -s < 0) 0
  have hfi : IntegrableOn f (Ioi 0) := by
    apply Integrable.mono hint
    · have hcont : Continuous f := (by fun_prop : Continuous (fun q : ℝ => Real.exp (-s*q))).mul
        relaxation_continuous
      exact hcont.aestronglyMeasurable
    · apply (ae_restrict_iff' measurableSet_Ioi).mpr
      exact ae_of_all _ (fun q hq => by
        have h := relaxation_bound hq
        rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        change |Real.exp (-s*q)*relaxationPart q| ≤ _
        rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h.1)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le h.2)
  have hdiff (q : ℝ) (hq : q ∈ Ioi (0 : ℝ)) : HasDerivAt f (D q) q := by
    have he := ((hasDerivAt_id q).const_mul (-s)).exp
    have hh := he.mul (relaxation_hasDerivAt hq)
    have hD : Real.exp (-s*q)*(-s*1)*relaxationPart q + Real.exp (-s*q)*
        (relaxationPart q-(Real.sqrt Real.pi*Real.sqrt q)⁻¹) = D q := by
      unfold D f
      ring
    have hh' := hh.congr_of_eventuallyEq (f := f) (Filter.Eventually.of_forall (fun _ => rfl))
    simpa only [id_eq,hD] using hh'
  have hcont : ContinuousWithinAt f (Ici 0) 0 :=
    ((by fun_prop : Continuous (fun q : ℝ => Real.exp (-s*q))).mul
      relaxation_continuous).continuousAt.continuousWithinAt
  have hlim : Tendsto f atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hs0))
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with q hq
      exact mul_nonneg (Real.exp_pos _).le (relaxation_bound hq).1
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with q hq
      change f q ≤ Real.exp (-(s*q))
      rw [← neg_mul]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (relaxation_bound hq).2
  have hDi : IntegrableOn D (Ioi 0) :=
    Integrable.sub (hfi.const_mul _) (laplace_factor_integrable hs0)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hdiff hDi hlim
  have h0 : f 0 = 1 := by simp [f,relaxationPart,CaputoErfIdentity.erf]
  unfold D at h
  rw [h0,zero_sub,integral_sub (hfi.const_mul _) (laplace_factor_integrable hs0),
    integral_const_mul,half_power_laplace hs0] at h
  have hsrt : 1 < Real.sqrt s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hs
  have hsq := Real.sq_sqrt hs0.le
  have hsrt₀ : Real.sqrt s ≠ 0 := (zero_lt_one.trans hsrt).ne'
  have hD : (1-s)/(Real.sqrt s*(1+Real.sqrt s)) - (Real.sqrt s)⁻¹ = -1 := by
    field_simp [hsrt₀,show 1+Real.sqrt s ≠ 0 by positivity]
    nlinarith
  change (∫ q in Ioi (0 : ℝ), f q) = _
  apply mul_left_cancel₀ (sub_ne_zero.mpr hs.ne)
  linear_combination h - hD

/-- In dimensionless time q = k²t, the analytic step solves the
zero-initial normalized half-order Kelvin–Voigt transfer equation
(1 + sqrt(s)) L[F](s) = 1/s. -/
theorem half_order_constitutive_transfer {s : ℝ} (hs : 1 < s) :
    (1+Real.sqrt s) * (∫ q in Ioi (0 : ℝ), Real.exp (-s*q)*scaledStep q) = 1/s := by
  have hs0 : 0 < s := by linarith
  have hi : IntegrableOn (fun q => Real.exp (-s*q)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith : -s < 0) 0
  have hh : IntegrableOn (fun q => Real.exp (-s*q)*relaxationPart q) (Ioi 0) := by
    apply Integrable.mono hi
    · exact ((by fun_prop : Continuous (fun q : ℝ => Real.exp (-s*q))).mul
        relaxation_continuous).aestronglyMeasurable
    · apply (ae_restrict_iff' measurableSet_Ioi).mpr
      exact ae_of_all _ (fun q hq => by
        simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        rw [abs_of_nonneg (relaxation_bound hq).1]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (relaxation_bound hq).2)
  have hfun (q : ℝ) : Real.exp (-s*q)*scaledStep q =
      Real.exp (-s*q) - Real.exp (-s*q)*relaxationPart q := by
    change Real.exp (-s*q)*(1-relaxationPart q) = _
    ring
  simp_rw [hfun]
  rw [integral_sub hi hh,integral_exp_mul_Ioi (neg_lt_zero.mpr hs0),
    relaxation_transform hs,mul_zero,Real.exp_zero]
  have hsq := Real.sq_sqrt hs0.le
  have hpos := Real.sqrt_pos.mpr hs0
  field_simp [hs0.ne',hpos.ne',show 1+Real.sqrt s ≠ 0 by positivity]
  nlinarith

theorem half_order_zero_initial : scaledStep 0 = 0 := by
  simp [scaledStep,CaputoErfIdentity.erf]

#print axioms half_order_constitutive_transfer
#print axioms half_order_zero_initial

end
end Calipse
