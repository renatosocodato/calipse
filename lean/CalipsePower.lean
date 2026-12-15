import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Calibration tail algebra and the density comparison for randomized tests. -/

namespace Calipse

noncomputable section

def uniformTail (center radius x : ℝ) : ℝ :=
  max 0 (min 1 ((center + radius - x) / (2 * radius)))

def additiveCutoff (p b α : ℝ) : ℝ := p + b * (1 - 2*α)
def relativeCutoff (p η α : ℝ) : ℝ := p * (1 + η * (1 - 2*α))

theorem additive_cutoff_monotone (b α : ℝ) : Monotone (fun p => additiveCutoff p b α) := by
  intro p q hpq
  exact add_le_add_left hpq _

theorem relative_cutoff_monotone {η α : ℝ} (hη : 0 ≤ η) (hη' : η < 1)
    (hα : α ≤ 1) : Monotone (fun p => relativeCutoff p η α) := by
  have hc : 0 ≤ 1 + η*(1-2*α) := by
    have := mul_nonneg hη (show 0 ≤ 2-2*α by linarith)
    nlinarith
  intro p q hpq
  exact mul_le_mul_of_nonneg_right hpq hc

theorem additive_uniform_size (p : ℝ) {b α : ℝ} (hb : 0 < b) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    uniformTail p b (additiveCutoff p b α) = α := by
  have h : (p+b-additiveCutoff p b α)/(2*b) = α := by
    unfold additiveCutoff
    apply (div_eq_iff (mul_ne_zero (by norm_num) hb.ne')).mpr
    ring
  simp [uniformTail, h, min_eq_right hα', max_eq_right hα]

theorem relative_uniform_size {p η α : ℝ} (hp : 0 < p) (hη : 0 < η)
    (hα : 0 ≤ α) (hα' : α ≤ 1) :
    uniformTail p (η*p) (relativeCutoff p η α) = α := by
  have h : relativeCutoff p η α = additiveCutoff p (η*p) α := by
    unfold relativeCutoff additiveCutoff
    ring
  rw [h]
  exact additive_uniform_size p (mul_pos hη hp) hα hα'

/-- Plateau and half-width are expressed in units of the target plateau. -/
theorem additive_uniform_power {p b α : ℝ} (hp : p ≤ 1) (hb : 0 < b) (hα : 0 ≤ α) :
    uniformTail 1 b (additiveCutoff p b α) = min 1 (α + (1-p)/(2*b)) := by
  have h : (1+b-additiveCutoff p b α)/(2*b) = α + (1-p)/(2*b) := by
    unfold additiveCutoff
    field_simp [hb.ne']
    ring
  rw [uniformTail, h, max_eq_right]
  exact le_min zero_le_one (add_nonneg hα (div_nonneg (sub_nonneg.mpr hp) (by positivity)))

theorem relative_uniform_power {p η α : ℝ} (hp : p ≤ 1) (hη : 0 < η)
    (hη' : η < 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    uniformTail 1 η (relativeCutoff p η α) =
      min 1 (α + (1-p)*(1/(2*η)+1/2-α)) := by
  have h : (1+η-relativeCutoff p η α)/(2*η) =
      α + (1-p)*(1/(2*η)+1/2-α) := by
    unfold relativeCutoff
    field_simp [hη.ne']
    ring
  have hpos : 0 ≤ 1/(2*η)+1/2-α := by
    have hhalf : (1/2 : ℝ) ≤ 1/(2*η) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  rw [uniformTail, h, max_eq_right]
  exact le_min zero_le_one (add_nonneg hα (mul_nonneg (sub_nonneg.mpr hp) hpos))

open MeasureTheory

private theorem weighted_test_integrable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {d t : Ω → ℝ} (hd : Integrable d m) (ht : Measurable t)
    (hbound : ∀ x, t x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x => t x * d x) m := by
  apply hd.bdd_mul ht.aestronglyMeasurable
  exact ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound x).1]
    exact (hbound x).2)

/-- Density comparison, including zero-density regions. The alternative test
may depend on any nuisance coordinate of the common dominating space. -/
theorem most_powerful_of_density_sign {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {d₀ d₁ proposed competitor : Ω → ℝ} {k : ℝ}
    (hk : 0 ≤ k) (h₀ : Integrable d₀ m) (h₁ : Integrable d₁ m)
    (hp : Measurable proposed) (hc : Measurable competitor)
    (hpb : ∀ x, proposed x ∈ Set.Icc (0 : ℝ) 1)
    (hcb : ∀ x, competitor x ∈ Set.Icc (0 : ℝ) 1)
    (hsign : ∀ x, 0 ≤ (proposed x - competitor x) * (d₁ x - k * d₀ x))
    (hsize : (∫ x, competitor x * d₀ x ∂m) ≤ ∫ x, proposed x * d₀ x ∂m) :
    (∫ x, competitor x * d₁ x ∂m) ≤ ∫ x, proposed x * d₁ x ∂m := by
  have p₀ := weighted_test_integrable h₀ hp hpb
  have p₁ := weighted_test_integrable h₁ hp hpb
  have c₀ := weighted_test_integrable h₀ hc hcb
  have c₁ := weighted_test_integrable h₁ hc hcb
  have hI : 0 ≤ ∫ x, (proposed x - competitor x) * (d₁ x - k * d₀ x) ∂m :=
    integral_nonneg hsign
  simp_rw [sub_mul, mul_sub, show ∀ a b : ℝ, a * (k*b) = k * (a*b) from fun a b => by ring] at hI
  have hpint : (∫ x, proposed x * d₁ x - k * (proposed x * d₀ x) ∂m) =
      (∫ x, proposed x * d₁ x ∂m) - k * (∫ x, proposed x * d₀ x ∂m) := by
    calc
      _ = (∫ x, proposed x * d₁ x ∂m) - (∫ x, k * (proposed x * d₀ x) ∂m) :=
        integral_sub p₁ (p₀.const_mul k)
      _ = _ := by rw [integral_const_mul]
  have hcint : (∫ x, competitor x * d₁ x - k * (competitor x * d₀ x) ∂m) =
      (∫ x, competitor x * d₁ x ∂m) - k * (∫ x, competitor x * d₀ x ∂m) := by
    calc
      _ = (∫ x, competitor x * d₁ x ∂m) - (∫ x, k * (competitor x * d₀ x) ∂m) :=
        integral_sub c₁ (c₀.const_mul k)
      _ = _ := by rw [integral_const_mul]
  have hOuter : (∫ x, proposed x*d₁ x - k*(proposed x*d₀ x) -
      (competitor x*d₁ x - k*(competitor x*d₀ x)) ∂m) =
      (∫ x, proposed x*d₁ x - k*(proposed x*d₀ x) ∂m) -
      (∫ x, competitor x*d₁ x - k*(competitor x*d₀ x) ∂m) :=
    integral_sub (p₁.sub (p₀.const_mul k)) (c₁.sub (c₀.const_mul k))
  rw [hOuter, hpint, hcint] at hI
  linarith [mul_nonneg hk (sub_nonneg.mpr hsize)]

#print axioms additive_uniform_size
#print axioms relative_uniform_size
#print axioms additive_uniform_power
#print axioms relative_uniform_power
#print axioms most_powerful_of_density_sign

end
end Calipse
