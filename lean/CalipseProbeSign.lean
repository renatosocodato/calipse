import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.Real
import Mathlib.Order.Interval.Set.Infinite

/-! A saturated interpolation probe cannot change sign at a nondegenerate
stationary zero. The topological argument also handles several zeros. -/
namespace Calipse
open Set Filter
open scoped Topology

theorem finite_zero_extrema_keep_sign (f : ℝ → ℝ) (hf : Continuous f)
    (hfin : {x : ℝ | x < 0 ∧ f x = 0}.Finite)
    (hextr : ∀ x < 0, f x = 0 → IsLocalExtr f x) :
    (∀ x < 0, 0 ≤ f x) ∨ ∀ x < 0, f x ≤ 0 := by
  let A := Iio (0 : ℝ) ∩ interior {x : ℝ | 0 ≤ f x}
  let B := Iio (0 : ℝ) ∩ interior {x : ℝ | f x ≤ 0}
  have hA : IsOpen A := isOpen_Iio.inter isOpen_interior
  have hB : IsOpen B := isOpen_Iio.inter isOpen_interior
  have hd : Disjoint A B := by
    refine Set.disjoint_left.mpr fun x ha hb => ?_
    have hnb := (hA.inter hB).mem_nhds ⟨ha,hb⟩
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hnb
    have hsub : Ioo (x-ε) (x+ε) ⊆ {y : ℝ | y < 0 ∧ f y = 0} := by
      intro y hy
      have hyb : y ∈ Metric.ball x ε := by
        rw [Real.ball_eq_Ioo]
        exact hy
      obtain ⟨⟨hleft,hl⟩,⟨_,hr⟩⟩ := he hyb
      have hr' : y ∈ {t : ℝ | f t ≤ 0} := interior_subset hr
      have hl' : y ∈ {t : ℝ | 0 ≤ f t} := interior_subset hl
      exact ⟨hleft, le_antisymm hr' hl'⟩
    exact (Set.Ioo_infinite (by linarith : x-ε < x+ε)) (hfin.subset hsub)
  have hc : Iio (0 : ℝ) ⊆ A ∪ B := by
    intro x hx
    by_cases hz : f x = 0
    · rcases hextr x hx hz with hmin | hmax
      · exact Or.inl ⟨hx, mem_interior_iff_mem_nhds.mpr (by
          change ∀ᶠ t in 𝓝 x, 0 ≤ f t
          change ∀ᶠ t in 𝓝 x, f x ≤ f t at hmin
          rwa [hz] at hmin)⟩
      · exact Or.inr ⟨hx, mem_interior_iff_mem_nhds.mpr (by
          change ∀ᶠ t in 𝓝 x, f t ≤ 0
          change ∀ᶠ t in 𝓝 x, f t ≤ f x at hmax
          rwa [hz] at hmax)⟩
    · rcases lt_or_gt_of_ne hz with hn | hp
      · refine Or.inr ⟨hx, ?_⟩
        exact interior_maximal (s := {y : ℝ | f y ≤ 0}) (t := {y : ℝ | f y < 0})
          (fun y hy => show y ∈ {t : ℝ | f t ≤ 0} from le_of_lt (show f y < 0 from hy))
          (isOpen_Iio.preimage hf) hn
      · refine Or.inl ⟨hx, ?_⟩
        exact interior_maximal (s := {y : ℝ | 0 ≤ f y}) (t := {y : ℝ | 0 < f y})
          (fun y hy => show y ∈ {t : ℝ | 0 ≤ f t} from le_of_lt (show 0 < f y from hy))
          (isOpen_Ioi.preimage hf) hp
  by_cases hn : (Iio (0 : ℝ) ∩ A).Nonempty
  · have hb := isPreconnected_Iio.subset_left_of_subset_union hA hB hd hc hn
    refine Or.inl fun x hx => ?_
    exact (interior_subset (hb hx).2 : x ∈ {t : ℝ | 0 ≤ f t})
  · refine Or.inr fun x hx => ?_
    rcases hc hx with hxA | hxB
    · exact (hn ⟨x,hx,hxA⟩).elim
    · exact (interior_subset hxB.2 : x ∈ {t : ℝ | f t ≤ 0})

theorem finite_stationary_nonzero_second_keep_sign (f : ℝ → ℝ) (hf : Continuous f)
    (hfin : {x : ℝ | x < 0 ∧ f x = 0}.Finite)
    (h₁ : ∀ x < 0, f x = 0 → deriv f x = 0)
    (h₂ : ∀ x < 0, f x = 0 → deriv (deriv f) x ≠ 0) :
    (∀ x < 0, 0 ≤ f x) ∨ ∀ x < 0, f x ≤ 0 := by
  apply finite_zero_extrema_keep_sign f hf hfin
  intro x hx hz
  rcases lt_or_gt_of_ne (h₂ x hx hz) with hn | hp
  · exact Or.inr (isLocalMax_of_deriv_deriv_neg hn (h₁ x hx hz) hf.continuousAt)
  · exact Or.inl (isLocalMin_of_deriv_deriv_pos hp (h₁ x hx hz) hf.continuousAt)

#print axioms finite_stationary_nonzero_second_keep_sign

end Calipse
