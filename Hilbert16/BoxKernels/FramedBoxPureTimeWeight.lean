import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
/-!
# Pure-time profile weight of a terminal box

On a terminal box every profile state power is zero. The weighted profile
derivative `∑ r_j X_j ∂_{X_j}` therefore vanishes at every profile point,
for every real function of the profile.
Source: 10-terminal.tex:211–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Finset

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Pure-time weights make the profile derivative identically zero. -/
theorem framed_box_pure_time_profile_weight
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (f : Space N.profiles.count → ℝ)
    (Y : Space N.profiles.count) :
    ∑ j, (N.profiles.statePower j : ℝ) * Y j *
      fderiv ℝ f Y (Pi.single j 1) = 0 := by
  refine Finset.sum_eq_zero ?_
  intro j _
  have hzero : (N.profiles.statePower j : ℝ) = 0 := by
    simp [N.pure_time j]
  rw [hzero, zero_mul, zero_mul]

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.framed_box_pure_time_profile_weight
