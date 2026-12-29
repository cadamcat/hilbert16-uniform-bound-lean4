import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.ScalarSubdivision.ResonanceMargins
/-! # Rate margins away from generator resonances

A linear annulus whose amplitude stays a fixed distance from every nonzero
generator resonance has a uniform positive slope margin. The same cover is
already a resonance subdivision when every linear annulus has some positive
margin.
Source: 09-subdivision.tex:607–635.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The same analytic data remain an annulus on any subpiece with the same
coordinate and scalar. -/
def AnnulusForm.restrict {P Q : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) (hsub : Q.region ⊆ P.region)
    (hcoord : Q.coordinate = P.coordinate) (hscalar : Q.scalar = P.scalar) :
    AnnulusForm Q ε where
  profiles := N.profiles
  factor := N.factor
  amplitude := N.amplitude
  clockPower := N.clockPower
  statePower := N.statePower
  amplitude_nonzero x hx := N.amplitude_nonzero x (hsub hx)
  positive_state x hx := by simpa only [hcoord] using N.positive_state x (hsub hx)
  normalized := N.normalized
  profile_only := N.profile_only
  bounds x hx := by simpa only [hcoord] using N.bounds x (hsub hx)
  identity x hx := by simpa only [hcoord, hscalar] using N.identity x (hsub hx)

end Hilbert16.ResonantRedo
