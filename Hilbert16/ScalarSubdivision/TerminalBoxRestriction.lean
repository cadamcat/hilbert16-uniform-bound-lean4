import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
/-! # Terminal forms on open physical subregions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P Q : ScalarIdentityPiece A} {ε : ℝ}

/-- A restriction in the same scalar coordinates preserves every terminal
room, profile tolerance and root margin. Source: 09-subdivision.tex:384–401. -/
def TerminalBoxForm.restrictTo (B : TerminalBoxForm P ε)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) : TerminalBoxForm Q ε where
  profiles := B.profiles
  pure_time := B.pure_time
  factor := B.factor
  amplitude := B.amplitude
  amplitude_positive x hx := B.amplitude_positive x (hsub hx)
  clockPower := B.clockPower
  profile_small x hx := by rw [hcoord]; exact B.profile_small x (hsub hx)
  room x hx := by rw [hcoord]; exact B.room x (hsub hx)
  identity x hx := by dsimp only; rw [hcoord, hscalar]; exact B.identity x (hsub hx)
  alternative := by
    rcases B.alternative with ⟨c, hc, hb⟩ | ⟨root, c, hc, hb, hroom⟩
    · exact Or.inl ⟨c, hc, fun x hx => by rw [hcoord]; exact hb x (hsub hx)⟩
    · refine Or.inr ⟨root, c, hc, ?_, ?_⟩
      · intro x hx
        dsimp only
        rw [hcoord]
        exact hb x (hsub hx)
      · rcases hroom with ⟨radius, hradius, hnear⟩
        refine ⟨radius, hradius, ?_⟩
        intro x hx
        dsimp only
        rw [hcoord]
        intro Y hY
        exact hnear x (hsub hx) Y hY

/-- A finite terminal subdivision restricts to any open physical
subpiece. Every child retains its original terminal chart.
Source: 09-subdivision.tex:384–401,543–555. -/
theorem ScalarPieceSubdivision.exists_restrict_terminal
    (D : ScalarPieceSubdivision P) (hD : ∀ k, Nonempty (TerminalBoxForm (D.piece k) ε))
    (Q : ScalarIdentityPiece A) (hsub : Q.region ⊆ P.region) :
    ∃ E : ScalarPieceSubdivision Q, ∀ k, Nonempty (TerminalBoxForm (E.piece k) ε) := by
  obtain ⟨E, hE⟩ := D.exists_restrict Q hsub
  refine ⟨E, fun k => ?_⟩
  obtain ⟨l, hl⟩ := hE k
  rw [hl]
  exact ⟨TerminalBoxForm.restrictTo (hD l).some (fun _ hx => hx.2) rfl rfl⟩

#print axioms TerminalBoxForm.restrictTo
#print axioms ScalarPieceSubdivision.exists_restrict_terminal

end Hilbert16.ScalarSubdivision
