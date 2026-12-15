import CalipseNormalIntegral
import CalipseExperiment
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strict gains and exact size at the same composite risk ceiling. -/
namespace Calipse

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section

theorem additive_strict_gain {p b α : ℝ} (hp : p < 1) (hb : 0 < b)
    (hα : 0 ≤ α) (hα' : α < 1) :
    α < uniformTail 1 b (additiveCutoff p b α) := by
  rw [additive_uniform_power hp.le hb hα]
  exact lt_min hα' (lt_add_of_pos_right _ (div_pos (sub_pos.mpr hp) (by positivity)))

theorem relative_strict_gain {p η α : ℝ} (hp : p < 1) (hη : 0 < η) (hη' : η < 1)
    (hα : 0 ≤ α) (hα' : α < 1) :
    α < uniformTail 1 η (relativeCutoff p η α) := by
  rw [relative_uniform_power hp.le hη hη' hα hα'.le]
  have hhalf : (1/2 : ℝ) ≤ 1/(2*η) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  exact lt_min hα' (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hp) (by linarith)))

theorem gaussian_size {p b z α : ℝ} (hb : 0 < b) (hz : cdf normalLaw z = 1-α) :
    ((normalLaw.map (fun x => p + b*x)) (Ioi (p+b*z))).toReal = α := by
  rw [gaussian_power_at_cutoff _ _ _ hb,sub_self,zero_div,zero_sub,standard_cdf_reflect,hz]
  ring

theorem gaussian_strict_gain {p b z α : ℝ} (hp : p < 1) (hb : 0 < b)
    (hz : cdf normalLaw z = 1-α) :
    α < ((normalLaw.map (fun x => 1 + b*x)) (Ioi (p+b*z))).toReal := by
  rw [gaussian_power_at_cutoff _ _ _ hb]
  have he : cdf normalLaw (-z) = α := by rw [standard_cdf_reflect,hz]; ring
  rw [← he]
  exact standard_cdf_strictMono (by linarith [div_pos (sub_pos.mpr hp) hb])

theorem collapsed_gap_forces_small_gain {p f ε : ℝ} (hp : p ≤ 1)
    (hf : f ≤ p) (hδ : 1-f ≤ ε) : 0 ≤ 1-p ∧ 1-p ≤ ε := by
  constructor <;> linarith

/-- There is no positive lower bound on the plateau gap over all final
times. A mixture over positive rates reaches its normalized plateau. -/
theorem late_reading_tends_to_plateau (ν : Measure (Ioi (0 : ℝ))) [IsProbabilityMeasure ν] :
    Tendsto (fun t : ℝ => 1 - ∫ u, Real.exp (-((u : ℝ)*t)) ∂ν) atTop (𝓝 1) := by
  have he : Tendsto (fun t : ℝ => ∫ u, Real.exp (-((u : ℝ)*t)) ∂ν) atTop (𝓝 0) := by
    have hh := tendsto_integral_filter_of_dominated_convergence (μ := ν)
      (F := fun t : ℝ => fun u : Ioi (0 : ℝ) => Real.exp (-((u : ℝ)*t)))
      (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
      (Filter.Eventually.of_forall (fun t => (by fun_prop :
        Continuous (fun u : Ioi (0 : ℝ) => Real.exp (-((u : ℝ)*t)))).aestronglyMeasurable))
      (by
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        exact ae_of_all _ (fun u => by
          rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
          exact neg_nonpos.mpr (mul_nonneg u.2.le ht)))
      (integrable_const _) (ae_of_all _ (fun u =>
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop u.2)))
    simpa using hh
  simpa using he.const_sub (1 : ℝ)

#print axioms late_reading_tends_to_plateau

#print axioms additive_strict_gain
#print axioms relative_strict_gain
#print axioms gaussian_strict_gain

end
end Calipse
