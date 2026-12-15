import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! A calculus proof of the two-crossing logic for the additive calibration
contrast. Strict sign witnesses and the slope formula are separate inputs. -/
namespace Calipse

open Set

theorem bell_slope_has_no_three_zeros {a z b : ℝ} (ha : a ≠ 0)
    {x y w : ℝ} (hxy : x < y) (hyw : y < w)
    (hx : a*Real.exp (-(x-z)^2/2)-b = 0)
    (hy : a*Real.exp (-(y-z)^2/2)-b = 0)
    (hw : a*Real.exp (-(w-z)^2/2)-b = 0) : False := by
  have h₁ : (x-z)^2 = (y-z)^2 := by
    have hh : a*Real.exp (-(x-z)^2/2) = a*Real.exp (-(y-z)^2/2) := by linarith
    have h := Real.exp_injective (mul_left_cancel₀ ha hh)
    linarith
  have h₂ : (y-z)^2 = (w-z)^2 := by
    have hh : a*Real.exp (-(y-z)^2/2) = a*Real.exp (-(w-z)^2/2) := by linarith
    have h := Real.exp_injective (mul_left_cancel₀ ha hh)
    linarith
  have h₃ : (x-y)*(x+y-2*z) = 0 := by nlinarith
  have h₄ : (y-w)*(y+w-2*z) = 0 := by nlinarith
  have h₅ := (mul_eq_zero.mp h₃).resolve_left (sub_ne_zero.mpr hxy.ne)
  have h₆ := (mul_eq_zero.mp h₄).resolve_left (sub_ne_zero.mpr hyw.ne)
  linarith

private theorem each_sign_change_has_root {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a < b) (ha : f a < 0) (hb : 0 < f b) :
    ∃ r ∈ Ioo a b, f r = 0 := by
  have hz : (0 : ℝ) ∈ Icc (f a) (f b) := ⟨ha.le,hb.le⟩
  obtain ⟨r, hr, h₀⟩ := intermediate_value_Icc hab.le hf.continuousOn hz
  exact ⟨r, ⟨lt_of_le_of_ne hr.1 (fun h => ha.ne (h ▸ h₀)),
    lt_of_le_of_ne hr.2 (fun h => hb.ne' (h ▸ h₀))⟩, h₀⟩

theorem additive_contrast_two_crossings {f : ℝ → ℝ} (hf : Continuous f)
    {a b cap : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < cap)
    (hz : f 0 = 0) (hneg : f a < 0) (hpos : 0 < f b)
    (hsat : ∀ x ≥ cap, f x < 0)
    (hder : ∀ x y w, 0 < x → x < y → y < w → w < cap →
      deriv f x = 0 → deriv f y = 0 → deriv f w = 0 → False) :
    ∃ l r, l ∈ Ioo a b ∧ r ∈ Ioo b cap ∧
      (∀ x > 0, f x = 0 ↔ x = l ∨ x = r) := by
  obtain ⟨l,hl,hfl⟩ := each_sign_change_has_root hf hab hneg hpos
  have hc := hsat cap le_rfl
  obtain ⟨r,hr,hfr⟩ := each_sign_change_has_root hf.neg hbc (by simpa using hpos)
    (by simpa using hc)
  have hfr' : f r = 0 := by simpa using hfr
  have hnot (x y w : ℝ) (hx : 0 < x) (hxy : x < y) (hyw : y < w) (hw : w < cap)
      (hxz : f x = 0) (hyz : f y = 0) (hwz : f w = 0) : False := by
    obtain ⟨a',ha',h₁⟩ := exists_deriv_eq_zero hx hf.continuousOn (hz.trans hxz.symm)
    obtain ⟨b',hb',h₂⟩ := exists_deriv_eq_zero hxy hf.continuousOn (hxz.trans hyz.symm)
    obtain ⟨c',hc',h₃⟩ := exists_deriv_eq_zero hyw hf.continuousOn (hyz.trans hwz.symm)
    exact hder a' b' c' ha'.1 (ha'.2.trans hb'.1) (hb'.2.trans hc'.1) (hc'.2.trans hw) h₁ h₂ h₃
  have hlr := hl.2.trans hr.1
  refine ⟨l,r,hl,hr,fun x hx => ⟨?_,?_⟩⟩
  · intro hxz
    have hxc : x < cap := lt_of_not_ge (fun h => (hsat x h).ne hxz)
    rcases lt_trichotomy x l with h | rfl | h
    · exact (hnot x l r hx h hlr hr.2 hxz hfl hfr').elim
    · exact Or.inl rfl
    · rcases lt_trichotomy x r with h' | rfl | h'
      · exact (hnot l x r (ha.trans hl.1) h h' hr.2 hfl hxz hfr').elim
      · exact Or.inr rfl
      · exact (hnot l r x (ha.trans hl.1) hlr h' hxc hfl hfr' hxz).elim
  · rintro (rfl | rfl)
    · exact hfl
    · exact hfr'

#print axioms bell_slope_has_no_three_zeros
#print axioms additive_contrast_two_crossings

end Calipse
