import CalipseScaledInputs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Order.Interval.Set.Infinite

/-! Spectral representation of the half-order analytic response. The
identity is obtained by differentiating a Cauchy-weighted Gaussian
integral, then using its value at zero. -/
namespace Calipse

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

private def halfLine : Measure ℝ := volume.restrict (Ioi 0)
private def cauchyWeight (x : ℝ) : ℝ := (1+x^2)⁻¹
private def cauchyGaussian (q x : ℝ) : ℝ := Real.exp (-(q*x^2))*cauchyWeight x
private def cauchyLaplace (q : ℝ) : ℝ := ∫ x, cauchyGaussian q x ∂halfLine

private theorem cauchyWeight_pos (x : ℝ) : 0 < cauchyWeight x := by
  unfold cauchyWeight
  exact inv_pos.mpr (by nlinarith [sq_nonneg x])

private theorem continuous_cauchyWeight : Continuous cauchyWeight := by
  unfold cauchyWeight
  exact (by fun_prop : Continuous (fun x : ℝ => 1+x^2)).inv₀
    (fun x => by nlinarith [sq_nonneg x])

private theorem continuous_cauchyGaussian (q : ℝ) : Continuous (cauchyGaussian q) :=
  (by fun_prop : Continuous (fun x : ℝ => Real.exp (-(q*x^2)))).mul continuous_cauchyWeight

private theorem integrable_cauchyWeight : Integrable cauchyWeight halfLine :=
  integrable_inv_one_add_sq.integrableOn

private theorem laplace_zero : cauchyLaplace 0 = Real.pi/2 := by
  unfold cauchyLaplace halfLine
  simp [cauchyGaussian,cauchyWeight,integral_Ioi_inv_one_add_sq]

private theorem laplace_integrable {q : ℝ} (hq : 0 ≤ q) :
    Integrable (cauchyGaussian q) halfLine := by
  apply integrable_cauchyWeight.mono (continuous_cauchyGaussian q).aestronglyMeasurable
  apply ae_of_all
  intro x
  unfold cauchyGaussian
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (cauchyWeight_pos x).le),
    Real.norm_eq_abs,abs_of_pos (cauchyWeight_pos x)]
  exact mul_le_of_le_one_left (cauchyWeight_pos x).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq (sq_nonneg _))))

private theorem laplace_continuous_zero : ContinuousWithinAt cauchyLaplace (Ici 0) 0 := by
  unfold ContinuousWithinAt cauchyLaplace
  apply tendsto_integral_filter_of_dominated_convergence cauchyWeight
  · exact Filter.Eventually.of_forall (fun q => (continuous_cauchyGaussian q).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with q hq
    apply ae_of_all
    intro x
    unfold cauchyGaussian
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (cauchyWeight_pos x).le)]
    exact mul_le_of_le_one_left (cauchyWeight_pos x).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq (sq_nonneg _))))
  · exact integrable_cauchyWeight
  · apply ae_of_all
    intro x
    have hc : Continuous (fun q => cauchyGaussian q x) := by unfold cauchyGaussian; fun_prop
    exact hc.continuousAt.continuousWithinAt

private theorem laplace_hasDerivAt {q : ℝ} (hq : 0 < q) :
    HasDerivAt cauchyLaplace
      (cauchyLaplace q - Real.sqrt (Real.pi/q)/2) q := by
  let derivative (r x : ℝ) := -x^2 * cauchyGaussian r x
  have hD (r x : ℝ) : HasDerivAt (fun z => cauchyGaussian z x) (derivative r x) r := by
    have h := ((((hasDerivAt_id r).mul_const (x^2)).neg).exp).mul_const (cauchyWeight x)
    unfold cauchyGaussian derivative
    have he : Real.exp (-(r*x^2)) * (-(x^2)) * cauchyWeight x =
        -(x^2) * (Real.exp (-(r*x^2))*cauchyWeight x) := by ring
    simpa only [cauchyGaussian,Pi.neg_apply,id_eq,one_mul,he] using h
  have hn (r x : ℝ) (hr : q/2 < r) : ‖derivative r x‖ ≤ Real.exp (-(q/2*x^2)) := by
    have hx : 0 ≤ x^2 := sq_nonneg x
    have hW : x^2*cauchyWeight x ≤ 1 := by
      unfold cauchyWeight
      rw [← div_eq_mul_inv]
      exact (div_le_one (by linarith)).mpr (by linarith)
    have hE : Real.exp (-(r*x^2)) ≤ Real.exp (-(q/2*x^2)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hr.le hx))
    have hEq : ‖derivative r x‖ = Real.exp (-(r*x^2))*(x^2*cauchyWeight x) := by
      unfold derivative cauchyGaussian
      rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg hx,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (cauchyWeight_pos x).le)]
      ring
    rw [hEq]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le hW).trans hE
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := halfLine) (F := cauchyGaussian) (F' := derivative)
    (Ioi_mem_nhds (show q/2 < q by linarith))
    (Filter.Eventually.of_forall (fun r => (continuous_cauchyGaussian r).aestronglyMeasurable))
    (laplace_integrable hq.le)
    ((by fun_prop : Continuous (fun x : ℝ => -(x^2))).mul
      (continuous_cauchyGaussian q)).aestronglyMeasurable
    (ae_of_all _ (fun x r hr => hn r x hr))
    (by simpa only [neg_mul,halfLine,IntegrableOn] using
      ((integrable_exp_neg_mul_sq (show 0 < q/2 by positivity)).integrableOn :
        Integrable (fun x => Real.exp (-(q/2)*x^2)) halfLine))
    (ae_of_all _ (fun x r _ => hD r x))
  have hfun : derivative q = fun x => cauchyGaussian q x - Real.exp (-(q*x^2)) := by
    funext x
    unfold derivative cauchyGaussian cauchyWeight
    have hx : 1 + x^2 ≠ 0 := by nlinarith [sq_nonneg x]
    field_simp [hx]
    ring
  have hd := h.2
  rw [hfun] at hd
  have he : Integrable (fun x => Real.exp (-(q*x^2))) halfLine := by
    simpa only [neg_mul,halfLine,IntegrableOn] using ((integrable_exp_neg_mul_sq hq).integrableOn :
      Integrable (fun x => Real.exp (-q*x^2)) halfLine)
  rw [integral_sub (laplace_integrable hq.le) he] at hd
  change HasDerivAt cauchyLaplace
    (cauchyLaplace q - ∫ x in Ioi (0 : ℝ), Real.exp (-(q*x^2))) q at hd
  simp only [← neg_mul] at hd
  rwa [integral_gaussian_Ioi q] at hd

theorem erf_derivative (x : ℝ) :
    HasDerivAt CaputoErfIdentity.erf ((2/Real.sqrt Real.pi)*Real.exp (-(x^2))) x := by
  have hc : Continuous (fun t : ℝ => Real.exp (-(t^2))) := by fun_prop
  unfold CaputoErfIdentity.erf
  exact (intervalIntegral.integral_hasDerivAt_right (a := 0)
    (hc.intervalIntegrable _ x) hc.aestronglyMeasurable.stronglyMeasurableAtFilter
    hc.continuousAt).const_mul _

/-- The Cauchy Gaussian mixture gives the FCAA analytic half-order
response. This identity holds for every nonnegative time parameter. -/
theorem half_order_spectral_integral (q : ℝ) (hq : 0 ≤ q) :
    scaledStep q = (2/Real.pi) *
      ∫ x in Ioi (0 : ℝ), (1-Real.exp (-(q*x^2)))*cauchyWeight x := by
  have hπ := Real.pi_pos
  have hsπ := Real.sqrt_pos.mpr hπ
  let f (s : ℝ) := Real.exp (-s)*cauchyLaplace s - (Real.pi/2)*
    (1-CaputoErfIdentity.erf (Real.sqrt s))
  have hf0 : f 0 = 0 := by simp [f,laplace_zero,CaputoErfIdentity.erf]
  have hdf {s : ℝ} (hs : 0 < s) : HasDerivAt f 0 s := by
    have ha := ((hasDerivAt_id s).neg.exp).mul (laplace_hasDerivAt hs)
    have hb := ((erf_derivative (Real.sqrt s)).comp s
      (Real.hasDerivAt_sqrt hs.ne')).const_sub 1
    have hh := ha.sub (hb.const_mul (Real.pi/2))
    have hroot : Real.sqrt (Real.pi/s) = Real.sqrt Real.pi / Real.sqrt s :=
      Real.sqrt_div hπ.le _
    have hs' := Real.sqrt_pos.mpr hs
    have hsπ2 := Real.sq_sqrt hπ.le
    have hcoef : (Real.pi/2)*(2/Real.sqrt Real.pi*(1/(2*Real.sqrt s))) =
        Real.sqrt (Real.pi/s)/2 := by
      rw [hroot]
      field_simp [hsπ.ne',hs'.ne']
      nlinarith
    have hz : Real.exp (-s) * -1 * cauchyLaplace s +
        Real.exp (-s)*(cauchyLaplace s-Real.sqrt (Real.pi/s)/2) -
        (Real.pi/2)*(-(2/Real.sqrt Real.pi * Real.exp (-(Real.sqrt s)^2) *
          (1/(2*Real.sqrt s)))) = 0 := by
      rw [Real.sq_sqrt hs.le,← hcoef]
      ring
    have he := hh.congr_of_eventuallyEq (f := f) (Filter.Eventually.of_forall (fun _ => rfl))
    simpa only [Pi.neg_apply,id_eq,hz] using he
  have hcont0 : ContinuousWithinAt f (Ici 0) 0 := by
    have hc : Continuous (fun s => (Real.pi/2)*(1-CaputoErfIdentity.erf (Real.sqrt s))) :=
      continuous_const.mul (continuous_const.sub
        ((continuous_iff_continuousAt.mpr fun x => (erf_derivative x).continuousAt).comp
          Real.continuous_sqrt))
    exact (((Real.continuous_exp.comp continuous_neg).continuousAt.continuousWithinAt).mul
      laplace_continuous_zero).sub hc.continuousAt.continuousWithinAt
  have hfq : f q = 0 := by
    rcases lt_or_eq_of_le hq with hq' | rfl
    · have hcont : ContinuousOn f (Icc 0 q) := fun s hs => by
        rcases lt_or_eq_of_le hs.1 with hpos | hz
        · exact (hdf hpos).continuousAt.continuousWithinAt
        · subst s
          exact hcont0.mono Icc_subset_Ici_self
      obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope f hq' hcont
        (fun s hs => (hdf hs.1).differentiableAt.differentiableWithinAt)
      rw [(hdf hx.1).deriv,hf0,sub_zero] at he
      exact (div_eq_zero_iff.mp he.symm).resolve_right (by linarith)
    · exact hf0
  have hL : cauchyLaplace q = Real.exp q * ((Real.pi/2)*
      (1-CaputoErfIdentity.erf (Real.sqrt q))) := by
    have h := sub_eq_zero.mp hfq
    calc
      _ = Real.exp q * (Real.exp (-q)*cauchyLaplace q) := by
        rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
      _ = _ := by rw [h]
  have he : (fun x => (1-Real.exp (-(q*x^2)))*cauchyWeight x) =
      fun x => cauchyWeight x-cauchyGaussian q x := by
    funext x
    unfold cauchyGaussian
    ring
  rw [he]
  change scaledStep q = (2/Real.pi)*(∫ x, cauchyWeight x-cauchyGaussian q x ∂halfLine)
  rw [integral_sub integrable_cauchyWeight (laplace_integrable hq)]
  have h0 : (∫ x, cauchyWeight x ∂halfLine) = cauchyLaplace 0 := by
    simp [cauchyLaplace,cauchyGaussian]
  rw [h0]
  change scaledStep q = (2/Real.pi)*(cauchyLaplace 0-cauchyLaplace q)
  rw [laplace_zero,hL]
  unfold scaledStep
  field_simp [Real.pi_ne_zero]

private def spectralDensity (x : ℝ) : ℝ := (2/Real.pi)*cauchyWeight x

private theorem density_positive (x : ℝ) : 0 < spectralDensity x :=
  mul_pos (div_pos (by norm_num) Real.pi_pos) (cauchyWeight_pos x)

private theorem measurable_density : Measurable (fun x => ENNReal.ofReal (spectralDensity x)) := by
  have hc : Continuous spectralDensity := continuous_const.mul continuous_cauchyWeight
  exact hc.measurable.ennreal_ofReal

def spectralFrequency : Measure ℝ :=
  halfLine.withDensity (fun x => ENNReal.ofReal (spectralDensity x))

instance : IsProbabilityMeasure spectralFrequency where
  measure_univ := by
    have h : Integrable spectralDensity halfLine :=
      (integrable_inv_one_add_sq.integrableOn : Integrable cauchyWeight halfLine).const_mul _
    rw [spectralFrequency,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ (fun x => (density_positive x).le))]
    have he : (∫ x, spectralDensity x ∂halfLine) = 1 := by
      unfold spectralDensity
      rw [integral_const_mul]
      have h0 : (∫ x, cauchyWeight x ∂halfLine) = cauchyLaplace 0 := by
        simp [cauchyLaplace,cauchyGaussian]
      rw [h0,laplace_zero]
      field_simp [Real.pi_ne_zero]
    rw [he,ENNReal.ofReal_one]

theorem spectralFrequency_support (x : ℝ) (hx : 0 < x) : x ∈ spectralFrequency.support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  have hP : ({y : ℝ | ENNReal.ofReal (spectralDensity y) ≠ 0}) = univ := by
    ext y
    simp [density_positive y]
  obtain ⟨V,hVU,hOpen,hV⟩ := mem_nhds_iff.mp hU
  have hN : V ∩ Ioi (0 : ℝ) ∈ 𝓝 x := inter_mem (hOpen.mem_nhds hV) (Ioi_mem_nhds hx)
  have hpos : 0 < spectralFrequency V := by
    rw [pos_iff_ne_zero,spectralFrequency,ne_eq,withDensity_apply_eq_zero measurable_density,hP,univ_inter]
    change halfLine V ≠ 0
    rw [halfLine,Measure.restrict_apply hOpen.measurableSet]
    exact (Measure.measure_pos_of_mem_nhds volume hN).ne'
  exact hpos.trans_le (measure_mono hVU)

/-- The probability coordinate x is mapped to the exponential node in
the closed unit interval. The rate parameter enters as k squared. -/
def spectralNode (k v : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨Real.exp (-(k^2*v^2)),(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _)))⟩

theorem continuous_spectralNode (k : ℝ) : Continuous (spectralNode k) := by
  exact (by fun_prop : Continuous (fun v : ℝ => Real.exp (-(k^2*v^2)))).subtype_mk _

def halfOrderLaw (k : ℝ) : Measure (Icc (0 : ℝ) 1) :=
  spectralFrequency.map (spectralNode k)

instance (k : ℝ) : IsProbabilityMeasure (halfOrderLaw k) :=
  Measure.isProbabilityMeasure_map (continuous_spectralNode k).measurable.aemeasurable

theorem half_order_measure_infinite_support (k : ℝ) (hk : 0 < k) :
    (halfOrderLaw k).support.Infinite := by
  have hs : (Ioi (0 : ℝ)).Infinite := Set.Ioi_infinite 0
  have hi : Set.InjOn (spectralNode k) (Ioi 0) := by
    intro x hx y hy h
    have hxy := Real.exp_injective (congrArg Subtype.val h)
    change -(k^2*x^2) = -(k^2*y^2) at hxy
    have he : x^2 = y^2 := mul_left_cancel₀ (pow_ne_zero 2 hk.ne') (by linarith)
    exact (sq_eq_sq₀ hx.le hy.le).mp he
  apply (hs.image hi).mono
  rintro _ ⟨x,hx,rfl⟩
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  obtain ⟨V,hVU,hOpen,hV⟩ := mem_nhds_iff.mp hU
  have hh := (continuous_spectralNode k).continuousAt.preimage_mem_nhds
    (hOpen.mem_nhds hV)
  have hpos := (Measure.mem_support_iff_forall x).mp (spectralFrequency_support x hx) _ hh
  have hmap : halfOrderLaw k V = spectralFrequency ((spectralNode k) ⁻¹' V) :=
    Measure.map_apply (continuous_spectralNode k).measurable hOpen.measurableSet
  exact (hmap ▸ hpos).trans_le (measure_mono hVU)

theorem half_order_mean_from_measure (k t : ℝ) (ht : 0 < t) :
    (∫ x, (1-(x : ℝ)^t) ∂halfOrderLaw k) = scaledStep (k^2*t) := by
  have hmeas : AEStronglyMeasurable (fun x : Icc (0 : ℝ) 1 => 1-(x : ℝ)^t)
      (halfOrderLaw k) := (continuous_const.sub
    ((Real.continuous_rpow_const ht.le).comp continuous_subtype_val)).aestronglyMeasurable
  rw [halfOrderLaw,integral_map (continuous_spectralNode k).measurable.aemeasurable hmeas]
  unfold spectralFrequency
  rw [integral_withDensity_eq_integral_toReal_smul measurable_density
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he (v : ℝ) : (ENNReal.ofReal (spectralDensity v)).toReal •
      (1-(spectralNode k v : ℝ)^t) =
      (2/Real.pi)*((1-Real.exp (-((k^2*t)*v^2)))*cauchyWeight v) := by
    rw [ENNReal.toReal_ofReal (density_positive v).le,smul_eq_mul]
    change spectralDensity v * (1-(Real.exp (-(k^2*v^2)))^t) = _
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    rw [show -(k^2*v^2)*t = -((k^2*t)*v^2) by ring]
    unfold spectralDensity
    ring
  simp_rw [he,integral_const_mul]
  exact (half_order_spectral_integral _ (mul_nonneg (sq_nonneg _) ht.le)).symm

#print axioms half_order_measure_infinite_support
#print axioms half_order_mean_from_measure

#print axioms half_order_spectral_integral

end
end Calipse
