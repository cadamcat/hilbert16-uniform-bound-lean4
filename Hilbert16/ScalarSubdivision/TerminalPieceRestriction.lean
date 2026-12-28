import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.BoxStateRestriction
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.TerminalBoxRestriction
/-! # Terminal and rank responses on open physical subpieces -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P Q : ScalarIdentityPiece A} {ε : ℝ}

/-- Restricting an annulus chart in the same coordinates preserves its
normalized factor, bounds and scalar identity.
Source: 09-subdivision.tex:233–254,543–555. -/
def AnnulusForm.restrictTo (F : AnnulusForm P ε)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) : AnnulusForm Q ε where
  profiles := F.profiles
  factor := F.factor
  amplitude := F.amplitude
  clockPower := F.clockPower
  statePower := F.statePower
  amplitude_nonzero := fun x hx => F.amplitude_nonzero x (hsub hx)
  positive_state := fun x hx => by rw [hcoord]; exact F.positive_state x (hsub hx)
  normalized := F.normalized
  profile_only := F.profile_only
  bounds := fun x hx => by rw [hcoord]; exact F.bounds x (hsub hx)
  identity := by
    intro x hx
    dsimp only
    rw [hscalar, hcoord]
    exact F.identity x (hsub hx)

/-- Each terminal alternative persists on an open subpiece with the same
scalar coordinates. -/
theorem terminalScalarPiece_restrictTo
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (h : terminalScalarPiece P ε) :
    terminalScalarPiece Q ε := by
  rcases h with hzero | hterminal | hannulus
  · apply Or.inl
    intro x hx
    rw [hscalar, hcoord]
    exact hzero x (hsub hx)
  · exact Or.inr (Or.inl ⟨TerminalBoxForm.restrictTo hterminal.some
      hsub hcoord hscalar⟩)
  · exact Or.inr (Or.inr ⟨AnnulusForm.restrictTo hannulus.some
      hsub hcoord hscalar⟩)

/-- Restrict a mixed terminal-or-rank subdivision to an open physical
subpiece, retaining every rank drop and terminal form.
Source: 09-subdivision.tex:543–555. -/
theorem ScalarPieceSubdivision.exists_restrict_terminal_or_rank
    (s : ScalarBoxState A) (D : ScalarPieceSubdivision P)
    (hD : ∀ l, terminalScalarPiece (D.piece l) ε ∨
      ∃ t : ScalarBoxState A, t.piece = D.piece l ∧ t.rank < s.rank)
    (Q : ScalarIdentityPiece A) (hsub : Q.region ⊆ P.region) :
    ∃ E : ScalarPieceSubdivision Q,
      ∀ k, terminalScalarPiece (E.piece k) ε ∨
        ∃ t : ScalarBoxState A, t.piece = E.piece k ∧ t.rank < s.rank := by
  obtain ⟨E, hE⟩ := D.exists_restrict Q hsub
  refine ⟨E, fun k => ?_⟩
  obtain ⟨l, hl⟩ := hE k
  have hsub' : (E.piece k).region ⊆ (D.piece l).region := by
    intro x hx
    rw [hl] at hx
    exact hx.2
  have hcoord : (E.piece k).coordinate = (D.piece l).coordinate := by
    rw [hl]
    rfl
  have hscalar : (E.piece k).scalar = (D.piece l).scalar := by
    rw [hl]
    rfl
  rcases hD l with hterminal | ⟨t, ht, hr⟩
  · left
    exact terminalScalarPiece_restrictTo hsub' hcoord hscalar hterminal
  · right
    let t' := ScalarBoxState.restrictTo t (E.piece k)
      (fun _ hx => by rw [hl] at hx; rw [ht]; exact hx.2)
      (by rw [hl, ht]; rfl) (by rw [hl, ht]; rfl)
    refine ⟨t', ?_, ?_⟩
    · rfl
    · change (ScalarBoxState.restrictTo t (E.piece k)
        (fun _ hx => by rw [hl] at hx; rw [ht]; exact hx.2)
        (by rw [hl, ht]; rfl) (by rw [hl, ht]; rfl)).rank < s.rank
      exact (ScalarBoxState.restrictTo_rank t _ _ _ _).trans_lt hr

#print axioms AnnulusForm.restrictTo
#print axioms terminalScalarPiece_restrictTo
#print axioms ScalarPieceSubdivision.exists_restrict_terminal_or_rank

end Hilbert16.ScalarSubdivision
