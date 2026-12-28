import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! # The width residual at a calibrated transverse input -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Set

/-- Use the reference logarithmic width at the desired physical point to
set the transverse coordinate. The residual at the evaluated logarithmic
width is bounded by the target width times the logarithmic error.
Source lines `05-elimination.tex:389–398,943–950`. -/
theorem calibrated_width_residual {w reference actual : ℝ} (close : |actual - reference| ≤ 1) :
    |(w / Real.exp reference) * Real.exp actual - w| ≤
      |w| * (Real.exp 1 * |actual - reference|) := by
  let Δ := actual - reference
  have onInterval : Δ ∈ Icc (-1 : ℝ) 1 := abs_le.mp close
  have zeroOnInterval : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have expBound := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => Real.differentiableAt_exp) (fun x hx => by
      rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr hx.2) zeroOnInterval onInterval
  simp only [Real.exp_zero, Real.norm_eq_abs, sub_zero] at expBound
  have identity : (w / Real.exp reference) * Real.exp actual - w = w * (Real.exp Δ - 1) := by
    rw [show Δ = actual - reference by rfl, Real.exp_sub]
    ring
  rw [identity, abs_mul]
  exact mul_le_mul_of_nonneg_left expBound (abs_nonneg w)

#print axioms calibrated_width_residual

end Hilbert16.CleanRoom
