import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The last charge argument is small on the inner room -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- For a real slope `s ≥ 1` and real `T > 0`, the product `s log T` is at most `T/2` plus a constant
depending only on `s`. -/
private lemma slope_mul_log_le_half (s T : ℝ) (hs : 1 ≤ s) (hT : 0 < T) :
    s * Real.log T ≤ T / 2 + (s * Real.log (2 * s) - s) := by
  have hs0 : 0 < s := by linarith
  have hc : 0 < 2 * s := by linarith
  have hsne : s ≠ 0 := hs0.ne'
  have h1 : Real.log (T / (2 * s)) ≤ T / (2 * s) - 1 := Real.log_le_sub_one_of_pos (div_pos hT hc)
  have h2 : Real.log (T / (2 * s)) = Real.log T - Real.log (2 * s) :=
    Real.log_div hT.ne' hc.ne'
  have h3 : s * (T / (2 * s)) = T / 2 := by
    field_simp
  have h4 : s * Real.log T ≤ s * (T / (2 * s) - 1 + Real.log (2 * s)) :=
    mul_le_mul_of_nonneg_left (by linarith) hs0.le
  have h5 : s * (T / (2 * s) - 1 + Real.log (2 * s)) = T / 2 + (s * Real.log (2 * s) - s) := by
    rw [mul_add, mul_sub, mul_one, h3]
    ring
  linarith

/-- For every inner clock in the inner room of the charge data, the last charge argument `q^{-1/d} log q` lies in the disc of
radius `X.radius / 2`.

Proof sketch: for real `T > 0` the pair `(q, T)` lies in `additiveAClockRoom X.threshold X.slope X.angle sign` once
`4 ‖q‖ < T` and `X.slope · log T < T − Re q` (the `q`-conditions of the clock room are those of the inner room; the angle
condition of a positive real `T` is `−(angle T) < 0`); such a `T` exists (`Real.log T / T → 0`, or take
`T := max (4‖q‖ + 1) (…)` with `Real.log_le_sub_one_of_pos`). Then `X.arguments_mem` gives
`‖chargeArguments X.denominator q T‖ < X.radius / 2`, and component `4` of `chargeArguments` (`ChargeData.lean:93`) is
`chargePower d (-1) q * Complex.log q`, at most the sup norm (`norm_le_pi_norm`). Source: `06-additive.tex:1065–1100`. -/
theorem norm_chargePower_neg_log_lt (X : AdditiveChargeData K model) (sign : Bool) {q : ℂ}
    (hq : q ∈ additiveInnerRoom X.threshold X.angle sign) :
    ‖chargePower X.denominator (-1) q * Complex.log q‖ < X.radius / 2 := by
  obtain ⟨hqre, hqim⟩ := hq
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 4 * ‖q‖ + 2 * |q.re| +
      2 * |X.slope * Real.log (2 * X.slope) - X.slope| + 2 := ⟨_, rfl⟩
  have hT0 : 0 < T := by
    rw [hT]
    positivity
  have hslope := slope_mul_log_le_half X.slope T X.slope_large hT0
  have hnT : ‖(T : ℂ)‖ = T := Complex.norm_of_nonneg hT0.le
  have hA : 0 < X.angle * T := mul_pos X.angle_positive hT0
  have hclk : (q, (T : ℂ)) ∈ additiveAClockRoom X.threshold X.slope X.angle sign := by
    simp only [additiveAClockRoom, Set.mem_ofPred_eq, hnT, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re]
    refine ⟨hqre, ?_, ?_, hqim, ?_⟩
    · have := norm_nonneg q
      have := abs_nonneg q.re
      have := abs_nonneg (X.slope * Real.log (2 * X.slope) - X.slope)
      linarith
    · have := le_abs_self q.re
      have := le_abs_self (X.slope * Real.log (2 * X.slope) - X.slope)
      have := norm_nonneg q
      linarith
    · cases sign <;> simp <;> linarith
  have harg := X.arguments_mem sign q (T : ℂ) hclk
  rw [Metric.mem_ball, dist_zero_right] at harg
  have h4 := norm_le_pi_norm (chargeArguments X.denominator q (T : ℂ)) (4 : Fin 5)
  change ‖chargePower X.denominator (-1) q * Complex.log q‖ ≤ _ at h4
  linarith

end Hilbert16.AdditiveA
