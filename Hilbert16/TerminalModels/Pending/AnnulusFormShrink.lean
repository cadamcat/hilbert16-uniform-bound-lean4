import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
/-! # Later tolerance for an annulus on a coordinate subpiece

The profile bound and the logarithmic-derivative error are the only data
that use the tolerance. A subpiece on which both are already below the
later tolerance keeps the factor, the exponents, and a resonant rate.
Source: 09-subdivision.tex:597–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint

/-- An annulus at tolerance `ε` restricts to tolerance `η` on a
coordinate-preserving subpiece once profiles and the logarithmic error
are already below `η`. The factor, exponents, and resonant rate persist. -/
theorem annulusForm_shrink {d a : ℕ} {A : PolynomialFieldFamily d a}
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
      M.clockPower = N.clockPower ∧ M.statePower = N.statePower := by
  have _ := hle
  let M : AnnulusForm Q η := {
    profiles := N.profiles
    factor := N.factor
    amplitude := N.amplitude
    clockPower := N.clockPower
    statePower := N.statePower
    amplitude_nonzero := fun x hx => N.amplitude_nonzero x (hsub hx)
    positive_state := fun x hx => by
      rw [hcoord]
      exact N.positive_state x (hsub hx)
    normalized := N.normalized
    profile_only := N.profile_only
    bounds := fun x hx => by
      have hb := N.bounds x (hsub hx)
      dsimp only at hb ⊢
      refine ⟨hprofile x hx, ?_, herror x hx⟩
      rw [hcoord]
      exact hb.2.1
    identity := fun x hx => by
      rw [hcoord, hscalar]
      exact N.identity x (hsub hx)
  }
  refine ⟨M, ?_, rfl, heq_of_eq rfl, rfl, rfl, rfl⟩
  obtain ⟨hprofiles, hfactor, hclock, hstate, hrate⟩ := hfit
  refine ⟨hprofiles, hfactor, hclock, hstate, ?_⟩
  intro h1 h0 x hx j hj
  exact hrate h1 h0 x (hsub hx) j hj

end Hilbert16.TerminalModels
