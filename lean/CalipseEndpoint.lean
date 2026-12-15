import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Compact-hull step in endpoint quadrature for arbitrary reading times. -/
namespace Calipse
open Set Filter Topology

private theorem right_in_neighbor {t : ℝ} {S : Set ℝ} (h : S ∈ 𝓝 t) :
    ∃ z, t < z ∧ z ∈ S := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨t + ε/2, by linarith, hsub ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, show t + ε/2 - t = ε/2 by ring,
    abs_of_nonneg (by positivity)]
  linarith

/-- An interior point decomposes into a positive mass at a distinguished
endpoint and a residual barycenter on the compact hull's frontier. -/
theorem compact_endpoint_decomposition {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {m e : E} (hm : m ∈ interior K)
    (hne : m ≠ e) :
    ∃ r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ ∃ q ∈ frontier K,
      m = r • e + (1-r) • q := by
  let f : ℝ → E := fun t => m + t • (m-e)
  have he : IsClosedEmbedding f := by
    exact (Homeomorph.addLeft m).isClosedEmbedding.comp
      (isClosedEmbedding_smul_left (sub_ne_zero.mpr hne))
  let S := f ⁻¹' K
  have hc : IsCompact S := he.isCompact_preimage hK
  have hz : f 0 = m := by simp [f]
  have hzero : (0 : ℝ) ∈ S := by
    change f 0 ∈ K
    rw [hz]
    exact interior_subset hm
  obtain ⟨t, ht⟩ := hc.exists_isGreatest ⟨0,hzero⟩
  have hpos : 0 < t := by
    have hN : K ∈ 𝓝 (f 0) := by
      rw [hz]
      exact mem_interior_iff_mem_nhds.mp hm
    obtain ⟨u, hu, huS⟩ := right_in_neighbor (he.continuous.continuousAt.preimage_mem_nhds hN)
    exact hu.trans_le (ht.2 huS)
  have hfront : f t ∈ frontier K := by
    refine ⟨subset_closure ht.1, ?_⟩
    intro hint
    obtain ⟨u, hu, huS⟩ := right_in_neighbor (he.continuous.continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hint))
    exact (not_lt_of_ge (ht.2 huS)) hu
  let r := t/(1+t)
  have hden : 0 < 1+t := by linarith
  have hr : r ∈ Ioo (0:ℝ) 1 := ⟨div_pos hpos hden, (div_lt_one hden).mpr (by linarith)⟩
  refine ⟨r, hr, f t, hfront, ?_⟩
  have hrt : (1-r)*t = r := by
    dsimp [r]
    field_simp [hden.ne']
    ring
  simp only [f, smul_add, smul_sub, smul_smul, hrt]
  symm
  calc
    _ = (1-r) • m + r • m := by abel
    _ = m := by rw [← add_smul, sub_add_cancel, one_smul]

#print axioms compact_endpoint_decomposition
end Calipse
