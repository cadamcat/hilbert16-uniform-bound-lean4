import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.FramedBoxPureTimeWeight
/-!
# Clocked factor weight on a pure-time box profile

The box identity multiplies the factor by the clock coefficient
`amplitude * τ ^ clockPower`. On a pure-time box that coefficient does not
depend on the profile, and the weighted profile derivative of the product
vanishes at `profiles.value p τ 1`.
Source: 10-terminal.tex:211–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Finset

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The clocked factor has vanishing pure-time profile derivative on the
box profile. -/
theorem framed_box_pure_time_clocked_factor_weight_on_profile
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (p : Space a)
    (τ z : ℝ) :
    ∑ j, (N.profiles.statePower j : ℝ) * (N.profiles.value p τ 1 j) *
      fderiv ℝ (fun Y =>
        (N.amplitude p * Real.rpow τ (N.clockPower : ℝ)) *
          N.factor.value p Y z)
        (N.profiles.value p τ 1) (Pi.single j 1) = 0 := by
  exact framed_box_pure_time_profile_weight N
    (fun Y => (N.amplitude p * Real.rpow τ (N.clockPower : ℝ)) *
      N.factor.value p Y z)
    (N.profiles.value p τ 1)

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.framed_box_pure_time_clocked_factor_weight_on_profile
