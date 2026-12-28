import Hilbert16.MixedLayers.Pending.MixedSepExpansion.NormalFamily
/-! # Constructing normally convergent families from summable majorants -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Metric
open scoped Topology

theorem normallySummableOn_of_continuous_majorant {E ι : Type*} [NormedAddCommGroup E]
    {U : Set E} (hU : IsOpen U) {f : ι → E → ℂ} {u : ι → ℝ}
    (hu : Summable u) (hup : ∀ i, 0 ≤ u i) {g : E → ℝ} (hg : ContinuousOn g U)
    (hb : ∀ i x, x ∈ U → ‖f i x‖ ≤ u i * g x) : NormallySummableOn f U := by
  intro x hx
  have hgn : {y | g y < g x + 1} ∈ 𝓝 x :=
    ((hg x hx).continuousAt (hU.mem_nhds hx)).preimage_mem_nhds
      (Iio_mem_nhds (by linarith : g x < g x + 1))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hx) hgn)
  refine ⟨r, hr, fun y hy => (hball hy).1, fun i => u i * (g x + 1), hu.mul_right _, ?_⟩
  intro i y hy
  exact (hb i y (hball hy).1).trans
    (mul_le_mul_of_nonneg_left (hball hy).2.le (hup i))

theorem normallySummableOn_reindex {E ι κ : Type*} [NormedAddCommGroup E]
    {U : Set E} {f : ι → E → ℂ} {g : κ → E → ℂ} (hf : NormallySummableOn f U)
    (e : ι → κ) (he : Function.Injective e)
    (heq : ∀ i x, g (e i) x = f i x) (hz : ∀ k, k ∉ range e → ∀ x, g k x = 0) :
    NormallySummableOn g U := by
  classical
  intro x hx
  obtain ⟨r, hr, hsub, u, hu, hb⟩ := hf x hx
  let v : κ → ℝ := fun k => if h : ∃ i, e i = k then u h.choose else 0
  have hve (i : ι) : v (e i) = u i := by
    have hi : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [v, dif_pos hi, he hi.choose_spec]
  have hvz : ∀ k, k ∉ range e → v k = 0 := by
    intro k hk
    simp only [mem_range] at hk
    exact dif_neg hk
  have hv : Summable v := (he.summable_iff hvz).mp (by simpa only [Function.comp_def, hve] using hu)
  refine ⟨r, hr, hsub, v, hv, ?_⟩
  intro k y hy
  by_cases hk : ∃ i, e i = k
  · obtain ⟨i, rfl⟩ := hk
    rw [heq, hve]
    exact hb i y hy
  · rw [hz k hk, hvz k hk, norm_zero]

theorem summable_real_finite_outer {I J : Type*} (f : I → J → ℝ) (s : Finset I)
    (hpos : ∀ i j, 0 ≤ f i j) (hz : ∀ i ∉ s, ∀ j, f i j = 0)
    (hs : ∀ i, Summable (f i)) : Summable (fun p : I × J => f p.1 p.2) := by
  classical
  apply (summable_prod_of_nonneg (fun p => hpos p.1 p.2)).mpr
  refine ⟨hs, summable_of_hasFiniteSupport ?_⟩
  apply s.finite_toSet.subset
  intro i hi
  by_contra hn
  exact hi (by simp only [hz i hn, tsum_zero])

end Hilbert16.MixedLayers.MixedSepExpansion
