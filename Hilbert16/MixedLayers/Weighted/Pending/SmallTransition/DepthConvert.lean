import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.MinMax
/-!
# From the depth in the real part of `L` to the depth in the leading real scale
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. As `ftExp_convert` (`Weighted/Pending/FastTransitionShifted.lean`, proved). Reduce to the exponents
(`Real.exp_add`, `Real.exp_le_exp`, `mul_le_mul_of_nonneg_left`). Case `N ≤ ε`: `min ε N = N`, the left exponent
`-(N/2) Lr ≤ 0`, and the right exponent `N (R + 1) + (N + ε) AL - (N - ε) AL Zx ≥ 0` since `Zx ≥ Zi - 1 ≥ -1`
(`abs_le`) and `(ε - N) AL Zx ≥ -(ε - N) AL ≥ -(N + ε) AL`. Case `N > ε`: `min ε N = ε`, `min 1 (ε/N) = ε/N`;
`(N - ε/2)(1 - ε/(4N)) = N - 3ε/4 + ε²/(8N) ≥ N - ε` (`field_simp`), so
`-(N - ε/2) Lr ≤ -(N - ε) AL Zi + (N - ε/2)(R + 1) ≤ -(N - ε) AL Zx + (N - ε) AL + N (R + 1)`. -/
/-- The depth `N - 2 min(ε, N)/4` in a real part `Lr ≥ AL Zi (1 - min(1, ε/N)/4) - R - 1` gives the depth `N - ε` in
any `Zx` within `1` of `Zi`, up to the factor `exp (N (R + 1) + (N + ε) AL)`. -/
theorem small_depth_convert {N ε AL Zi Zx Lr R Kt : ℝ} (hN : 0 < N) (hε : 0 < ε) (hAL : 0 < AL) (hZi : 0 ≤ Zi)
    (hZx : |Zx - Zi| ≤ 1) (hR : 0 ≤ R) (hKt : 0 ≤ Kt) (hL0 : 0 ≤ Lr)
    (hL : AL * Zi * (1 - min 1 (ε / N) / 4) - R - 1 ≤ Lr) :
    Kt * Real.exp (-((N - 2 * (min ε N / 4)) * Lr)) ≤
      Kt * Real.exp (N * (R + 1) + (N + ε) * AL) * Real.exp (-((N - ε) * AL * Zx)) := by
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hKt
  apply Real.exp_le_exp.mpr
  rcases le_or_gt N ε with hNε | hNε
  · -- Case N ≤ ε: the left exponent is ≤ 0 and the right exponent is ≥ 0.
    rw [min_eq_right hNε]
    have hZx1 : -1 ≤ Zx := by linarith [(abs_le.mp hZx).1]
    have h1 : 0 ≤ N / 2 * Lr := mul_nonneg (by linarith) hL0
    have h2 : 0 ≤ (ε - N) * AL * (Zx + 1) :=
      mul_nonneg (mul_nonneg (by linarith) hAL.le) (by linarith)
    have h3 : 0 ≤ N * R := mul_nonneg hN.le hR
    have h4 : 0 ≤ N * AL := mul_nonneg hN.le hAL.le
    linarith
  · -- Case ε < N: the minimum is ε, and the inner ratio ε / N lies in [0, 1].
    rw [min_eq_left hNε.le]
    have hq1 : ε / N ≤ 1 := (div_le_one hN).mpr hNε.le
    rw [min_eq_right hq1] at hL
    have hq0 : 0 ≤ ε / N := div_nonneg hε.le hN.le
    have hqN : ε / N * N = ε := div_mul_cancel₀ ε hN.ne'
    generalize ε / N = q at hq0 hqN hL hq1
    subst hqN
    have hqN' : 0 ≤ (1 - q) * N := mul_nonneg (by linarith) hN.le
    have hc : 0 ≤ N - 2 * (q * N / 4) := by linarith
    have h1 : (N - 2 * (q * N / 4)) * (AL * Zi * (1 - q / 4) - R - 1) ≤
        (N - 2 * (q * N / 4)) * Lr :=
      mul_le_mul_of_nonneg_left hL hc
    have hq2 : 0 ≤ q / 4 + q ^ 2 / 8 := by linarith [sq_nonneg q]
    have h2 : 0 ≤ AL * Zi * (N * (q / 4 + q ^ 2 / 8)) :=
      mul_nonneg (mul_nonneg hAL.le hZi) (mul_nonneg hN.le hq2)
    have h3 : 0 ≤ (N - q * N) * AL * (1 - (Zx - Zi)) :=
      mul_nonneg (mul_nonneg (by linarith) hAL.le) (by linarith [(abs_le.mp hZx).2])
    have h4 : 0 ≤ q * N * (R + 1) := mul_nonneg (mul_nonneg hq0 hN.le) (by linarith)
    have h5 : 0 ≤ q * N * AL := mul_nonneg (mul_nonneg hq0 hN.le) hAL.le
    linarith

end Hilbert16.MixedLayers
