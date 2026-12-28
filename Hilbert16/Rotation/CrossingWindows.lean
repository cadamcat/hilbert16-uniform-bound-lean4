import Mathlib.Topology.Order.Compact
import Hilbert16.Challenge
import Hilbert16.Rotation.ReturnGeometry
/-! # Uniform crossing windows and separation from the middle of a periodic curve -/

noncomputable section

namespace Hilbert16.Rotation

open Set Filter
open scoped Topology

/-- A continuous scalar function positive at both ends of a period is positive on small
closed time windows around those ends. -/
theorem exists_positive_crossing_windows {b : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hb : Continuous b) (hzero : 0 < b 0) (hlast : 0 < b T) :
    ∃ δ : ℝ, 0 < δ ∧ δ < T / 2 ∧
      (∀ t ∈ Icc 0 δ, 0 < b t) ∧ (∀ t ∈ Icc (T - δ) (T + δ), 0 < b t) := by
  obtain ⟨r₀, hr₀, hstart⟩ := Metric.eventually_nhds_iff.mp
    ((hb.continuousAt (x := 0)).eventually (Ioi_mem_nhds hzero))
  obtain ⟨r₁, hr₁, hend⟩ := Metric.eventually_nhds_iff.mp
    ((hb.continuousAt (x := T)).eventually (Ioi_mem_nhds hlast))
  let δ : ℝ := min (min r₀ r₁) T / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr₀ : δ < r₀ := by
    dsimp [δ]
    have := min_le_left r₀ r₁
    have := min_le_left (min r₀ r₁) T
    linarith
  have hδr₁ : δ < r₁ := by
    dsimp [δ]
    have := min_le_right r₀ r₁
    have := min_le_left (min r₀ r₁) T
    linarith
  have hδT : δ < T / 2 := by
    dsimp [δ]
    have := min_le_right (min r₀ r₁) T
    linarith
  refine ⟨δ, hδ, hδT, ?_, ?_⟩
  · intro t ht
    apply hstart
    simpa [Real.dist_eq, abs_of_nonneg ht.1] using ht.2.trans_lt hδr₀
  · intro t ht
    apply hend
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]

/-- Injectivity over a fundamental period separates each compact middle interval from the base
point by a positive spatial distance. -/
theorem exists_middle_separation {z : ℝ → Plane} {T δ : ℝ}
    (hz : Continuous z) (hinj : InjOn z (Ico 0 T))
    (hδ : 0 < δ) (hδT : δ < T / 2) :
    ∃ β : ℝ, 0 < β ∧ ∀ t ∈ Icc δ (T - δ), β < dist (z t) (z 0) := by
  have hpos : ∀ t ∈ Icc δ (T - δ), 0 < dist (z t) (z 0) := by
    intro t ht
    apply dist_pos.mpr
    intro heq
    have ht0 : t = 0 := hinj ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨le_rfl, by linarith⟩ heq
    linarith [ht.1]
  obtain ⟨β, hβ, hbound⟩ := isCompact_Icc.exists_forall_le'
    (hz.dist continuous_const).continuousOn hpos
  refine ⟨β / 2, by positivity, ?_⟩
  intro t ht
  have := hbound t ht
  linarith

end Hilbert16.Rotation
