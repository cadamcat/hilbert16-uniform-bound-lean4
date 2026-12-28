import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! # The exceptional contribution to an adjacent logarithmic gap -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

/-- A contribution to the adjacent gap bounded on the next scale and one
uncapped clock give separate logarithmic bounds. Source `02-flags.tex:793–829`. -/
theorem initialExceptional_log_gap
    {gap f clock x B : ℝ} (gapNonnegative : 0 ≤ gap) (fOne : 1 ≤ f)
    (xNonnegative : 0 ≤ x) (cap : 0 ≤ B) (clockBound : clock ≤ f)
    (contribution : gap ≤ B * Real.exp f + x * Real.exp clock) :
    Real.log (1 + gap) ≤ Real.log (2 + x) + (1 + Real.log (1 + B)) * f := by
  have expOne : 1 ≤ Real.exp f := Real.one_le_exp (by linarith)
  have clockExp := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr clockBound) xNonnegative
  have size : 1 + gap ≤ (2 + x) * ((1 + B) * Real.exp f) := by
    calc
      _ ≤ (1 + B + x) * Real.exp f := by linarith only [contribution, clockExp, expOne]
      _ ≤ (2 + x) * ((1 + B) * Real.exp f) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        nlinarith only [cap, xNonnegative, mul_nonneg cap xNonnegative]
  have logged := Real.log_le_log (show 0 < 1 + gap by linarith) size
  rw [Real.log_mul (by linarith : 2 + x ≠ 0) (by positivity),
    Real.log_mul (by linarith : 1 + B ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at logged
  have logNonnegative : 0 ≤ Real.log (1 + B) := Real.log_nonneg (by linarith)
  have extra := le_mul_of_one_le_right logNonnegative fOne
  nlinarith only [logged, extra]

#print axioms initialExceptional_log_gap

end Hilbert16.FramePolynomial.ChartRoomAssembly
