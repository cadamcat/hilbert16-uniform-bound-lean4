import Hilbert16.ScalarSubdivision.StateScaling
import Hilbert16.ScalarSubdivision.ClockChange
/-! # Euler clock changes after actual state scaling -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- State scaling preserves the old clock, so the same clock center and
orientation remain valid on every retained physical subregion.
Source: 09-subdivision.tex:78–105,479–493. -/
def clockChangeDomain_afterStateScaling (s : Space a → ℝ → ℝ)
    (D : StateScalingDomain P s) (c : Space a → ℝ) (σ : ℝ)
    (E : ClockChangeDomain P c σ) (hsub : D.region ⊆ E.region) :
    ClockChangeDomain (stateScalingPiece P s D) c σ where
  region := D.region
  subset := Subset.rfl
  fiber_open := D.fiber_open
  definable := D.definable
  center_definable := globallySubanalyticOn_mono E.center_definable D.definable hsub
  positive_clock x hx := E.positive_clock x (hsub hx)

end Hilbert16.ScalarSubdivision
