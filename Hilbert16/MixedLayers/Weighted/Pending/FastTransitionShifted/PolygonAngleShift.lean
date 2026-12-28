import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
/-!
# The polygon angle condition under small shifts of the clocks
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. `‖L₀‖ ≥ L₀.re ≥ 4`, `‖W₀‖ ≥ W₀.re ≥ 2` (`Complex.re_le_norm`). `2 + ‖L‖ ≤ 3 + ‖L₀‖ ≤ e ‖L₀‖`
(`Real.add_one_le_exp` gives `e ≥ 2`, so `(e - 1) ‖L₀‖ ≥ 4 ≥ 3`), hence `0 ≤ log (2 + ‖L‖) ≤ log ‖L₀‖ + 1`
(`Real.log_le_log`, `Real.log_mul`, `Real.log_exp`, `Real.log_nonneg`); `log ‖L₀‖ + 1 ≥ 0`. `‖W‖ ≤ ‖W₀‖ + 1 ≤ 2 ‖W₀‖`.
So `K log (2 + ‖L‖) ‖W‖ ≤ 2 K (log ‖L₀‖ + 1) ‖W₀‖ ≤ ‖L₀‖ W₀.re / 4`. On the other side `‖L‖ ≥ ‖L₀‖ - 1 ≥ ‖L₀‖ / 2`
and `W.re ≥ W₀.re - 1 ≥ W₀.re / 2 ≥ 0` (`Complex.abs_re_le_norm` of `W - W₀`), so `‖L‖ W.re ≥ ‖L₀‖ W₀.re / 4`. -/
/-- The polygon angle condition `K log (2 + ‖L‖) ‖W‖ ≤ ‖L‖ Re W` holds at clocks within `1` of clocks satisfying it with
`8 K` and `log ‖L₀‖ + 1`. -/
theorem polygon_angle_of_near {L₀ W₀ L W : ℂ} {K : ℝ} (hK : 0 ≤ K) (hL : ‖L - L₀‖ ≤ 1)
    (hW : ‖W - W₀‖ ≤ 1) (hL₀ : 4 ≤ L₀.re) (hW₀ : 2 ≤ W₀.re)
    (h : 8 * K * (Real.log ‖L₀‖ + 1) * ‖W₀‖ ≤ ‖L₀‖ * W₀.re) :
    K * Real.log (2 + ‖L‖) * ‖W‖ ≤ ‖L‖ * W.re := by
  -- Norm and real-part bounds coming from the two one-unit shifts.
  have hLn : |‖L‖ - ‖L₀‖| ≤ 1 := (abs_norm_sub_norm_le L L₀).trans hL
  have hWn : |‖W‖ - ‖W₀‖| ≤ 1 := (abs_norm_sub_norm_le W W₀).trans hW
  have hWre : |(W - W₀).re| ≤ 1 := (Complex.abs_re_le_norm (W - W₀)).trans hW
  obtain ⟨hL1, hL2⟩ := abs_le.mp hLn
  obtain ⟨hW1, hW2⟩ := abs_le.mp hWn
  obtain ⟨hR1, hR2⟩ := abs_le.mp hWre
  rw [Complex.sub_re] at hR1 hR2
  have ha4 : 4 ≤ ‖L₀‖ := hL₀.trans (Complex.re_le_norm L₀)
  have hb2 : 2 ≤ ‖W₀‖ := hW₀.trans (Complex.re_le_norm W₀)
  have hpos : (0:ℝ) < ‖L₀‖ := by linarith
  have hnL : 0 ≤ ‖L‖ := norm_nonneg L
  have hnW : 0 ≤ ‖W‖ := norm_nonneg W
  -- Two-sided bounds on ‖L‖, ‖W‖ and Re W.
  have hL_lo : ‖L₀‖ / 2 ≤ ‖L‖ := by linarith
  have hW_hi : ‖W‖ ≤ 2 * ‖W₀‖ := by linarith
  have hW_re : W₀.re / 2 ≤ W.re := by linarith
  -- Logarithmic bounds: 0 ≤ log (2 + ‖L‖) ≤ log ‖L₀‖ + 1.
  have he2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hlog_lo : 0 ≤ Real.log (2 + ‖L‖) := Real.log_nonneg (by linarith)
  have hlogA : 0 ≤ Real.log ‖L₀‖ := Real.log_nonneg (by linarith)
  have hlog_hi : Real.log (2 + ‖L‖) ≤ Real.log ‖L₀‖ + 1 := by
    have h2a : 2 * ‖L₀‖ ≤ Real.exp 1 * ‖L₀‖ := mul_le_mul_of_nonneg_right he2 hpos.le
    have hle : 2 + ‖L‖ ≤ Real.exp 1 * ‖L₀‖ := by linarith
    have hmono := Real.log_le_log (by linarith) hle
    rw [Real.log_mul (Real.exp_pos 1).ne' hpos.ne', Real.log_exp] at hmono
    linarith
  -- Chain: K log(2 + ‖L‖) ‖W‖ ≤ K (log ‖L₀‖ + 1) (2 ‖W₀‖) ≤ (‖L₀‖ / 2) (Re W₀ / 2) ≤ ‖L‖ Re W.
  have hKl : 0 ≤ K * (Real.log ‖L₀‖ + 1) := mul_nonneg hK (by linarith)
  have hstep1 : K * Real.log (2 + ‖L‖) * ‖W‖ ≤ K * (Real.log ‖L₀‖ + 1) * (2 * ‖W₀‖) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_hi hK) hnW).trans
      (mul_le_mul_of_nonneg_left hW_hi hKl)
  have hstep2 : K * (Real.log ‖L₀‖ + 1) * (2 * ‖W₀‖) ≤ ‖L₀‖ * W₀.re / 4 := by
    linarith
  have hstep3 : ‖L₀‖ / 2 * (W₀.re / 2) ≤ ‖L‖ * W.re :=
    mul_le_mul hL_lo hW_re (by linarith) hnL
  linarith

end Hilbert16.MixedLayers
