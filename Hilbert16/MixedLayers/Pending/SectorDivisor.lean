import Mathlib.Analysis.Complex.Basic
/-!
# Real shifts of a large complex number in a sector
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. If `0 ≤ t`: `‖t + c‖ ^ 2 = t ^ 2 + 2 t c.re + ‖c‖ ^ 2`
(`Complex.sq_norm`, `Complex.normSq_apply`) `≥ t ^ 2 - t ‖c‖ + ‖c‖ ^ 2 ≥ (3/4) ‖c‖ ^ 2`
(by `hre`), so `‖t + c‖ ≥ ‖c‖ / 2`. If `t < 0`, then `-N < t` gives `|t| < N` and
`‖t + c‖ ≥ ‖c‖ - |t| ≥ ‖c‖ - N ≥ ‖c‖ / 2` since `‖c‖ > 64 (N + 1)` (`norm_sub_norm_le`,
`Complex.norm_real`). -/
/-- A real shift bounded below by `-N` keeps a complex number of modulus above
`64 (N + 1)` in the sector `Re c > -‖c‖ / 2` at least half its modulus away
from zero. -/
theorem half_norm_le_norm_real_add {c : ℂ} {t N : ℝ} (hN : 0 ≤ N) (hc : 64 * (N + 1) < ‖c‖)
    (hre : -‖c‖ / 2 < c.re) (ht : -N < t) : ‖c‖ / 2 ≤ ‖(t : ℂ) + c‖ := by
  by_cases ht0 : 0 ≤ t
  · have hnorm_sq : ‖(t : ℂ) + c‖ ^ 2 = t ^ 2 + 2 * t * c.re + ‖c‖ ^ 2 := by
      calc
        ‖(t : ℂ) + c‖ ^ 2 = Complex.normSq ((t : ℂ) + c) := Complex.sq_norm _
        _ = Complex.normSq (t : ℂ) + Complex.normSq c +
            2 * (((t : ℂ) * star c).re) := Complex.normSq_add _ _
        _ = t ^ 2 + 2 * t * c.re + ‖c‖ ^ 2 := by
          simp [Complex.normSq_eq_norm_sq, Complex.mul_re]
          ring
    have hcross : 2 * t * (-‖c‖ / 2) ≤ 2 * t * c.re :=
      mul_le_mul_of_nonneg_left hre.le (by positivity)
    have hsq : (‖c‖ / 2) ^ 2 ≤ ‖(t : ℂ) + c‖ ^ 2 := by
      nlinarith [sq_nonneg (t - ‖c‖ / 2)]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  · have htneg : t < 0 := lt_of_not_ge ht0
    have htn : -t < N := by linarith
    have hrN : N ≤ ‖c‖ / 2 := by
      calc
        N ≤ 32 * (N + 1) := by nlinarith [hN]
        _ ≤ ‖c‖ / 2 := le_of_lt (by nlinarith [hc])
    have hshift : ‖c‖ - ‖(t : ℂ) + c‖ ≤ |t| := by
      calc
        ‖c‖ - ‖(t : ℂ) + c‖ ≤ ‖c - ((t : ℂ) + c)‖ := norm_sub_norm_le _ _
        _ = ‖((-t : ℝ) : ℂ)‖ := by
          congr 1
          push_cast
          ring
        _ = |t| := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ -t),
            abs_of_neg htneg]
    have habs : |t| ≤ N := by rw [abs_of_neg htneg]; linarith
    linarith

end Hilbert16.MixedLayers
