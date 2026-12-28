import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.TerminalModels.Pending.AnnulusFormShrink
/-! # A framed annulus at a later tolerance

The profile bound and the logarithmic-derivative error are the only data
that use the tolerance. On a coordinate-preserving subpiece where both are
already below a later tolerance, the same frame still accepts the annulus.
Source: 09-subdivision.tex:597–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint

/-- An annulus framed at tolerance `ε` stays framed by the same frame at
every later tolerance `η`, on a coordinate-preserving subpiece where the
profiles and the logarithmic-derivative error are already below `η`.
The factor is unchanged up to `HEq`.
Source: 09-subdivision.tex:597–650. -/
theorem annulusForm_later {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P Q : ScalarIdentityPiece A} {η ε : ℝ} (hle : η ≤ ε)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (N : AnnulusForm P ε)
    (hprofile : ∀ x ∈ Q.region, ∀ j,
      |N.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1
        (Q.coordinate x).2 j| < η)
    (herror : ∀ x ∈ Q.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (Q.coordinate x).1 (Q.coordinate x).2
      |N.factor.value p X 0 - 1| +
        |∑ j, (N.profiles.statePower j : ℝ) * X j *
          fderiv ℝ (fun Y => N.factor.value p Y 0) X (Pi.single j 1)| < η)
    {F : TerminalAnalyticFrame} (hfit : N.FitsFrame F) :
    ∃ M : AnnulusForm Q η, M.FitsFrame F ∧ M.profiles = N.profiles ∧
      HEq M.factor N.factor ∧ M.amplitude = N.amplitude ∧
      M.clockPower = N.clockPower ∧ M.statePower = N.statePower :=
  annulusForm_shrink hle hsub hcoord hscalar N hprofile herror hfit

#print axioms annulusForm_later

end Hilbert16.TerminalModels
