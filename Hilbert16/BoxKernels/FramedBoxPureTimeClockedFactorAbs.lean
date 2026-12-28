import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.FramedBoxPureTimeClockedFactor
/-!
# Absolute clocked factor weight on a pure-time box profile

On a pure-time box the weighted profile derivative of the clocked factor
vanishes, so its absolute value is zero at `profiles.value p τ 1`.
Source: 10-terminal.tex:211–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Finset

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The absolute clocked profile derivative on the box profile is zero. -/
theorem framed_box_pure_time_clocked_factor_weight_abs
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (p : Space a)
    (τ z : ℝ) :
    |∑ j, (N.profiles.statePower j : ℝ) * (N.profiles.value p τ 1 j) *
      fderiv ℝ (fun Y =>
        (N.amplitude p * Real.rpow τ (N.clockPower : ℝ)) *
          N.factor.value p Y z)
        (N.profiles.value p τ 1) (Pi.single j 1)| = 0 := by
  rw [framed_box_pure_time_clocked_factor_weight_on_profile N p τ z]
  exact abs_zero

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.framed_box_pure_time_clocked_factor_weight_abs
