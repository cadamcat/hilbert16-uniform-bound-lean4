import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.FramedBoxPureTimeClockedFactorAbs
/-!
# Clocked factor weight inside a positive box scale

On a pure-time box the absolute weighted profile derivative of the
clocked factor is zero, so it lies strictly below any positive box scale.
Source: 10-terminal.tex:211–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Finset

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A positive box scale dominates the absolute clocked profile derivative. -/
theorem framed_box_pure_time_clocked_factor_weight_lt
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (hε : 0 < ε)
    (p : Space a)
    (τ z : ℝ) :
    |∑ j, (N.profiles.statePower j : ℝ) * (N.profiles.value p τ 1 j) *
      fderiv ℝ (fun Y =>
        (N.amplitude p * Real.rpow τ (N.clockPower : ℝ)) *
          N.factor.value p Y z)
        (N.profiles.value p τ 1) (Pi.single j 1)| < ε := by
  rw [framed_box_pure_time_clocked_factor_weight_abs N p τ z]
  exact hε

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.framed_box_pure_time_clocked_factor_weight_lt
