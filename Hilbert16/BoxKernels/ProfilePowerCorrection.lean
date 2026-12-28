import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.ProfileLogCorrection
/-!
# Profile power correction from the log-correction

Exponentiating the logarithmic correction gives a positive analytic profile
function taking value one at the origin and solving the diagonal power
equation there. This is the clock correction the additive action consumes.
Source: 10-terminal.tex:275–280.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Filter
open scoped Topology

variable {n : ℕ}

/-- The positive power correction solving the diagonal power equation at the origin. -/
theorem analytic_profile_power_correction
    (H R : Space n → ℝ)
    (hH : AnalyticAt ℝ H 0) (hR : AnalyticAt ℝ R 0)
    (hR0 : R 0 = 0) (hH0 : H 0 ≠ 0)
    (lam : ℝ) (hlam : lam ≠ 0) :
    ∃ h : Space n → ℝ, AnalyticAt ℝ h 0 ∧ h 0 = 1 ∧
      (∀ᶠ X in 𝓝 (0 : Space n), 0 < h X) ∧
      ∀ᶠ X in 𝓝 (0 : Space n),
        H X = H 0 * (h X) ^ lam + R X * Real.log (h X) := by
  obtain ⟨Θ, hΘ, hΘ0, hev⟩ := analytic_profile_log_correction H R hH hR hR0 hH0 lam hlam
  refine ⟨fun X => Real.exp (Θ X), hΘ.rexp', ?_, ?_, ?_⟩
  · show Real.exp (Θ 0) = 1
    rw [hΘ0, Real.exp_zero]
  · exact Eventually.of_forall fun X => Real.exp_pos _
  · filter_upwards [hev] with X hX
    have e1 : (Real.exp (Θ X)) ^ lam = Real.exp (lam * Θ X) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm (Θ X) lam]
    have e2 : Real.log (Real.exp (Θ X)) = Θ X := Real.log_exp _
    show H X = H 0 * (Real.exp (Θ X)) ^ lam +
      R X * Real.log (Real.exp (Θ X))
    rw [e1, e2]
    exact hX

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.analytic_profile_power_correction
