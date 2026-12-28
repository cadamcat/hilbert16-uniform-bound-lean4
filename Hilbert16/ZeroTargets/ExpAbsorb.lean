import Mathlib.Analysis.SpecialFunctions.Exp
/-
Zero subtrees: absorbing fixed exponential growth into arbitrary decay.

Mathematical names only. A function with a fixed-exponent exponential bound
in a smaller scale, where that scale is a small multiple of a nonnegative
larger scale, inherits arbitrary-order decay in the larger scale. This is
the real-analysis core of the growth transfer: the child growth bound
plus little-o absorption give the requested preliminary order. Source:
03-separation.tex:1255–1264.
-/
namespace Hilbert16.ZeroTargets

/-- Fixed growth plus little-o absorption give arbitrary decay. -/
theorem exp_decay_absorb {C a N E : ℝ} (_hC : 0 < C) (hN : N < a) (hE : 0 < E)
    {S₀ S₁ : ℝ → ℝ} {start : ℝ}
    (hnonneg : ∀ u, start ≤ u → 0 ≤ S₀ u)
    (hratio : ∀ u, start ≤ u → C * S₁ u ≤ ((a - N) / 2) * S₀ u)
    {f : ℝ → ℂ} (hbound : ∀ u, start ≤ u → ‖f u‖ ≤ E * Real.exp (C * S₁ u)) :
    ∃ M, 0 < M ∧ ∀ u, start ≤ u →
      ‖f u‖ * Real.exp (-a * S₀ u) ≤ M * Real.exp (-N * S₀ u) := by
  refine ⟨E, hE, fun u hu => ?_⟩
  have e1' : C * S₁ u + -a * S₀ u ≤ -N * S₀ u := by
    have h1 : C * S₁ u ≤ ((a - N) / 2) * S₀ u := hratio u hu
    have h2 : ((a - N) / 2) * S₀ u + -a * S₀ u ≤ -N * S₀ u := by
      have hdiff : ((a - N) / 2) * S₀ u + -a * S₀ u - -N * S₀ u
          = -(((a - N) / 2) * S₀ u) := by ring
      have hnn : (0 : ℝ) ≤ ((a - N) / 2) * S₀ u :=
        mul_nonneg (by linarith) (hnonneg u hu)
      linarith
    linarith
  calc ‖f u‖ * Real.exp (-a * S₀ u)
      ≤ (E * Real.exp (C * S₁ u)) * Real.exp (-a * S₀ u) :=
        mul_le_mul_of_nonneg_right (hbound u hu) (Real.exp_pos _).le
    _ = E * (Real.exp (C * S₁ u) * Real.exp (-a * S₀ u)) := by rw [mul_assoc]
    _ = E * Real.exp (C * S₁ u + -a * S₀ u) := by rw [← Real.exp_add]
    _ ≤ E * Real.exp (-N * S₀ u) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e1') hE.le

#print axioms exp_decay_absorb

/-- Cross-geometry ratios compose through a common path scale. -/
theorem detRatio_via_commonPath {Dc Dp Pc Pp : ℝ → ℝ} {C δ : ℝ} {start : ℝ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hupper : ∀ u, start ≤ u → Dc u ≤ Real.exp 1 * Pc u)
    (hlittle : ∀ u, start ≤ u → Pc u ≤ δ * Pp u)
    (hlower : ∀ u, start ≤ u → Pp u ≤ Real.exp 1 * Dp u) :
    ∀ u, start ≤ u → C * Dc u ≤ (C * Real.exp 1 * (δ * Real.exp 1)) * Dp u := by
  intro u hu
  calc C * Dc u ≤ C * (Real.exp 1 * Pc u) :=
        mul_le_mul_of_nonneg_left (hupper u hu) hC
    _ ≤ C * (Real.exp 1 * (δ * Pp u)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact hlittle u hu
    _ ≤ C * (Real.exp 1 * (δ * (Real.exp 1 * Dp u))) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_left _ hδ
        exact hlower u hu
    _ = (C * Real.exp 1 * (δ * Real.exp 1)) * Dp u := by ring

#print axioms detRatio_via_commonPath

end Hilbert16.ZeroTargets
