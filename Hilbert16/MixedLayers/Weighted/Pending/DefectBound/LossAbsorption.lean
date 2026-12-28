import Hilbert16.MixedLayers.Weighted.Chart
/-! # Absorbing polynomial losses in a cutoff precision -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

/-- Polynomial powers of the scale budget and inverse pole margin cost only their
logarithms, leaving half of the fixed exponential precision. -/
theorem polynomial_absorb {a Bδ BW εδ εW P W δ U : ℝ} {N M : ℕ}
    (hP : 0 ≤ P) (hW : 0 < W) (hδ : 0 < δ) (hU : 0 ≤ U)
    (hlogδ : Real.log δ⁻¹ ≤ Bδ + εδ * U)
    (hlogW : Real.log W ≤ BW + εW * U)
    (hbudget : (N : ℝ) * εδ + (M : ℝ) * εW ≤ a / 2) :
    P * δ⁻¹ ^ N * W ^ M * Real.exp (-(a * U)) ≤
      P * Real.exp ((N : ℝ) * Bδ + (M : ℝ) * BW) * Real.exp (-((a / 2) * U)) := by
  have hδpow : δ⁻¹ ^ N = Real.exp ((N : ℝ) * Real.log δ⁻¹) := by
    rw [Real.exp_nat_mul, Real.exp_log (inv_pos.mpr hδ)]
  have hWpow : W ^ M = Real.exp ((M : ℝ) * Real.log W) := by
    rw [Real.exp_nat_mul, Real.exp_log hW]
  rw [hδpow, hWpow]
  calc
    P * Real.exp ((N : ℝ) * Real.log δ⁻¹) * Real.exp ((M : ℝ) * Real.log W) *
        Real.exp (-(a * U)) =
        P * Real.exp ((N : ℝ) * Real.log δ⁻¹ + (M : ℝ) * Real.log W - a * U) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
      ring
    _ ≤ P * Real.exp ((N : ℝ) * Bδ + (M : ℝ) * BW - (a / 2) * U) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hP
      have hδbound := mul_le_mul_of_nonneg_left hlogδ (Nat.cast_nonneg N)
      have hWbound := mul_le_mul_of_nonneg_left hlogW (Nat.cast_nonneg M)
      have hpay := mul_le_mul_of_nonneg_right hbudget hU
      nlinarith
    _ = P * Real.exp ((N : ℝ) * Bδ + (M : ℝ) * BW) * Real.exp (-((a / 2) * U)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
