import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences
/-!
# Subsequences and limiting directions

A finite real sequence either has a convergent subsequence or escapes to
infinity with a convergent normalized direction of norm one.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Set Filter
open scoped Topology

/-- Compactness separates bounded residuals from a limiting direction at
infinity. The subsequence maps are strictly increasing. -/
theorem convergent_or_direction {n : ℕ} (x : ℕ → Fin n → ℝ) :
    (∃ (v : Fin n → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (x ∘ φ) atTop (𝓝 v)) ∨
    (∃ (v : Fin n → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ ‖v‖ = 1 ∧
      Tendsto (fun q => ‖x (φ q)‖) atTop atTop ∧
      Tendsto (fun q => ‖x (φ q)‖⁻¹ • x (φ q)) atTop (𝓝 v)) := by
  classical
  by_cases hbounded : ∃ R : ℝ, ∃ᶠ q in atTop, ‖x q‖ ≤ R
  · obtain ⟨R, hR⟩ := hbounded
    obtain ⟨v, _, φ, hφ, hv⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).tendsto_subseq'
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hR)
    exact Or.inl ⟨v, φ, hφ, hv⟩
  · right
    have hnorm : Tendsto (fun q => ‖x q‖) atTop atTop := by
      apply tendsto_atTop.mpr
      intro R
      have hR : ¬∃ᶠ q in atTop, ‖x q‖ ≤ R := fun h => hbounded ⟨R, h⟩
      exact (not_frequently.mp hR).mono (fun q h => (lt_of_not_ge h).le)
    have hnormalized : ∀ q, ‖x q‖⁻¹ • x q ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := by
      intro q
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm]
      by_cases h : x q = 0
      · simp [h]
      · simp [(norm_ne_zero_iff.mpr h)]
    obtain ⟨v, _, φ, hφ, hv⟩ :=
      (isCompact_closedBall (0 : Fin n → ℝ) 1).tendsto_subseq hnormalized
    have hnormφ := hnorm.comp hφ.tendsto_atTop
    have hunit : ∀ᶠ q in atTop, ‖‖x (φ q)‖⁻¹ • x (φ q)‖ = 1 := by
      filter_upwards [hnormφ.eventually_gt_atTop 0] with q hq
      change 0 < ‖x (φ q)‖ at hq
      simp [norm_smul, norm_inv, norm_norm, ne_of_gt hq]
    have hunitlim : Tendsto (fun q => ‖‖x (φ q)‖⁻¹ • x (φ q)‖) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr' (hunit.mono fun _ h => h.symm)
    exact ⟨v, φ, hφ, tendsto_nhds_unique hv.norm hunitlim, hnormφ, hv⟩

#print axioms convergent_or_direction

end Hilbert16.FlagSequences
