import Hilbert16.FlagPaths.TowerCompare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.VerticalRoom
/-! # Uniform polynomial lower bounds for the outward scale decrease -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

/-- Every fixed polynomial loss in the outward decrease is eventually smaller than its
reference exponential, at one threshold for the common controls. -/
theorem exists_polynomial_gain_threshold (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (p : ℕ) (B : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L, L₀ ≤ L → B ≤ c * Real.exp L / (C * (1 + L) ^ p) := by
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1
    (Hilbert16.FlagPaths.eventually_poly_le_exp (B * C / c) p)
  refine ⟨max 1 L₁, le_max_left _ _, ?_⟩
  intro L hL
  have hLpos : 0 < 1 + L := by linarith [hL.trans' (le_max_left 1 L₁)]
  apply (le_div_iff₀ (mul_pos hC (pow_pos hLpos p))).mpr
  have hmul := mul_le_mul_of_nonneg_left (hL₁ L ((le_max_right _ _).trans hL)) hc.le
  have heq : c * ((B * C / c) * (1 + L) ^ p) = B * (C * (1 + L) ^ p) := by
    field_simp [hc.ne'] <;> ring
  rwa [heq] at hmul

end Hilbert16.MixedLayers.ChargeLeadTransition
