import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.SubJetBounds
/-! # Combining the four costs of a weighted positive error -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {q : ℕ}

/-- Parent factor growth cancels its reserved part of the positive error
allowance. Only the total source count and base growth remain. -/
theorem subJetBound_weighted_positive_error
    {U : Set (ComplexSpace q)} (hU : IsOpen U)
    {W B C E : ComplexSpace q → ℂ}
    (hWs : ContDiffOn ℝ (⊤ : ℕ∞) W U) (hBs : ContDiffOn ℝ (⊤ : ℕ∞) B U)
    (hCs : ContDiffOn ℝ (⊤ : ℕ∞) C U) (hEs : ContDiffOn ℝ (⊤ : ℕ∞) E U)
    {x : ComplexSpace q} (hx : x ∈ U) {word : List (ComplexDerivativeSlot q)}
    {Dw Db Dc Dp u e M n N eta etaB epsilon budget : ℝ}
    (hDw : 0 ≤ Dw) (hDb : 0 ≤ Db) (hDc : 0 ≤ Dc) (hDp : 0 ≤ Dp) (hu : 0 ≤ u)
    (hspare : budget ≤ M - (2 * N + 1) * eta - etaB - 3 * epsilon)
    (hW : SubJetBound W x word (Dw * Real.exp (-(e - epsilon) * u)))
    (hB : SubJetBound B x word (Db * Real.exp (etaB * u)))
    (hC : SubJetBound C x word (Dc * Real.exp ((n * eta + epsilon) * u)))
    (hP : SubJetBound E x word
      (Dp * Real.exp (-(M - e - (2 * N + 1 - n) * eta - epsilon) * u))) :
    SubJetBound (fun y => W y * B y * C y * E y) x word
      (((2 : ℝ) ^ word.length) ^ 3 * Dw * Db * Dc * Dp * Real.exp (-budget * u)) := by
  have hmul := subJetBound_mul hU ((hWs.mul hBs).mul hCs) hEs hx
    (subJetBound_mul hU (hWs.mul hBs) hCs hx
      (subJetBound_mul hU hWs hBs hx hW hB) hC) hP
  refine hmul.mono ?_
  calc
    _ = (((2 : ℝ) ^ word.length) ^ 3 * Dw * Db * Dc * Dp) *
        Real.exp (-(M - (2 * N + 1) * eta - etaB - 3 * epsilon) * u) := by
      calc
        _ = (((2 : ℝ) ^ word.length) ^ 3 * Dw * Db * Dc * Dp) *
            (Real.exp (-(e - epsilon) * u) * Real.exp (etaB * u) *
              Real.exp ((n * eta + epsilon) * u) *
              Real.exp (-(M - e - (2 * N + 1 - n) * eta - epsilon) * u)) := by ring
        _ = _ := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
    _ ≤ (((2 : ℝ) ^ word.length) ^ 3 * Dw * Db * Dc * Dp) * Real.exp (-budget * u) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith

end Hilbert16.ExponentialMonomial
