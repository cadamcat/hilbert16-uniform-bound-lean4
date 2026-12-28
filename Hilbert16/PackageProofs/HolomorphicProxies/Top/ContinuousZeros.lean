import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-!
# Continuous graphs of unique vertical zeros

Strict decrease and continuity at fixed interior heights make the unique
zeros continuous, including at the start of a closed forward ray.
Source: 03-separation.tex:413–433.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter
open scoped Topology

/-- Unique interior zeros of strictly decreasing slices vary continuously.
Only continuity in the parameter at fixed interior heights is needed. -/
theorem continuousOn_zero_of_strictAntiOn {s : Set ℝ} {a b root : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    (hf : ∀ u ∈ s, ∀ v ∈ Ioo (a u) (b u),
      ContinuousWithinAt (fun x => f x v) s u)
    (hroot : ∀ u ∈ s, root u ∈ Ioo (a u) (b u) ∧ f u (root u) = 0)
    (hanti : ∀ u ∈ s, StrictAntiOn (f u) (Ioo (a u) (b u))) :
    ContinuousOn root s := by
  intro u hu
  obtain ⟨hmem, hzero⟩ := hroot u hu
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨v, hlv, hvr⟩ := exists_between (max_lt hmem.1 hl)
    have hv : v ∈ Ioo (a u) (b u) :=
      ⟨(le_max_left _ _).trans_lt hlv, hvr.trans hmem.2⟩
    have hpositive : 0 < f u v := by
      simpa only [hzero] using hanti u hu hv hmem hvr
    have hbounds : ∀ᶠ x in 𝓝[s] u, v ∈ Ioo (a x) (b x) :=
      ((ha u hu).eventually (gt_mem_nhds hv.1)).and
        ((hb u hu).eventually (lt_mem_nhds hv.2))
    filter_upwards [self_mem_nhdsWithin, hbounds,
      (hf u hu v hv).eventually (lt_mem_nhds hpositive)] with x hx hvx hfx
    obtain ⟨hrx, hzx⟩ := hroot x hx
    have hvrx : v < root x := by
      by_contra h
      have hle := (hanti x hx).antitoneOn hrx hvx (le_of_not_gt h)
      rw [hzx] at hle
      exact (not_le_of_gt hfx) hle
    exact ((le_max_right _ _).trans_lt hlv).trans hvrx
  · intro l hl
    obtain ⟨v, hrv, hvl⟩ := exists_between (lt_min hmem.2 hl)
    have hv : v ∈ Ioo (a u) (b u) :=
      ⟨hmem.1.trans hrv, hvl.trans_le (min_le_left _ _)⟩
    have hnegative : f u v < 0 := by
      simpa only [hzero] using hanti u hu hmem hv hrv
    have hbounds : ∀ᶠ x in 𝓝[s] u, v ∈ Ioo (a x) (b x) :=
      ((ha u hu).eventually (gt_mem_nhds hv.1)).and
        ((hb u hu).eventually (lt_mem_nhds hv.2))
    filter_upwards [self_mem_nhdsWithin, hbounds,
      (hf u hu v hv).eventually (gt_mem_nhds hnegative)] with x hx hvx hfx
    obtain ⟨hrx, hzx⟩ := hroot x hx
    have hrvx : root x < v := by
      by_contra h
      have hle := (hanti x hx).antitoneOn hvx hrx (le_of_not_gt h)
      rw [hzx] at hle
      exact (not_le_of_gt hfx) hle
    exact hrvx.trans (hvl.trans_le (min_le_right _ _))


/-- Extend the unique zero on a closed forward ray to a continuous real
function, retaining its equation, uniqueness and the positive side. -/
theorem exists_continuous_zero_graph {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {start : ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (hf : ∀ u, start ≤ u → ∀ v ∈ Ioo (a u) (b u),
      ContinuousWithinAt (fun x => f x v) (Ici start) u)
    (hzero : ∀ u, start ≤ u → ∃ v ∈ Ioo (a u) (b u), f u v = 0)
    (hanti : ∀ u, start ≤ u → StrictAntiOn (f u) (Ioo (a u) (b u))) :
    ∃ side : ℝ → ℝ, Continuous side ∧
      ∀ u, start ≤ u → side u ∈ Ioo (a u) (b u) ∧ f u (side u) = 0 ∧
        (∀ v ∈ Ioo (a u) (b u), f u v = 0 ↔ v = side u) ∧
        (∀ v ∈ Ioo (a u) (b u), 0 < f u v ↔ v < side u) := by
  classical
  let raw (u : ℝ) : ℝ := if hu : start ≤ u then (hzero u hu).choose else 0
  have hraw (u : ℝ) (hu : start ≤ u) : raw u ∈ Ioo (a u) (b u) ∧ f u (raw u) = 0 := by
    dsimp only [raw]
    rw [dite_eq_left hu]
    exact (hzero u hu).choose_spec
  have hrawContinuous : ContinuousOn raw (Ici start) :=
    continuousOn_zero_of_strictAntiOn ha.continuousOn hb.continuousOn hf hraw hanti
  let side (u : ℝ) : ℝ := raw (max start u)
  have hcontinuous : Continuous side :=
    hrawContinuous.comp_continuous (continuous_const.max continuous_id)
      (fun u => le_max_left start u)
  refine ⟨side, hcontinuous, ?_⟩
  intro u hu
  have hside : side u = raw u := by dsimp only [side]; rw [max_eq_right hu]
  obtain ⟨hmem, hroot⟩ := hraw u hu
  rw [← hside] at hmem hroot
  refine ⟨hmem, hroot, ?_, ?_⟩
  · intro v hv
    constructor
    · intro hz
      exact (hanti u hu).injOn hv hmem (hz.trans hroot.symm)
    · rintro rfl
      exact hroot
  · intro v hv
    have h := (hanti u hu).lt_iff_gt hmem hv
    change f u (side u) < f u v ↔ v < side u at h
    rwa [hroot] at h

end Hilbert16.PackageProofs.HolomorphicProxies
