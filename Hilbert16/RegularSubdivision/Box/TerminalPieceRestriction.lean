import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.BoxStateRestriction
import Hilbert16.RegularSubdivision.Box.TerminalBoxRestriction
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.TerminalPieceRestriction
/-! # Terminal and rank_reg responses on open physical subpieces -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P Q : ScalarIdentityPiece A} {ε : ℝ}

/-- Each terminal alternative persists on an open subpiece with the same
scalar coordinates. -/
theorem terminalScalarPiece_restrictTo_reg
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (h : terminalScalarPiece_reg P ε) :
    terminalScalarPiece_reg Q ε := by
  rcases h with hzero | hterminal | hannulus
  · apply Or.inl
    intro x hx
    rw [hscalar, hcoord]
    exact hzero x (hsub hx)
  · exact Or.inr (Or.inl (hterminal.restrictTo hsub hcoord hscalar))
  · exact Or.inr (Or.inr (hannulus.restrictTo hsub hcoord hscalar))

/-- Restrict a mixed terminal-or-rank_reg subdivision to an open physical
subpiece, retaining every rank_reg drop and terminal form.
Source: 09-subdivision.tex:543–555. -/
theorem ScalarPieceSubdivision.exists_restrict_terminal_or_rank_reg
    (s : ScalarBoxState_reg A) (D : ScalarPieceSubdivision P)
    (hD : ∀ l, terminalScalarPiece_reg (D.piece l) ε ∨
      ∃ t : ScalarBoxState_reg A, t.piece = D.piece l ∧ t.rank_reg < s.rank_reg)
    (Q : ScalarIdentityPiece A) (hsub : Q.region ⊆ P.region) :
    ∃ E : ScalarPieceSubdivision Q,
      ∀ k, terminalScalarPiece_reg (E.piece k) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = E.piece k ∧ t.rank_reg < s.rank_reg := by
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
    exact terminalScalarPiece_restrictTo_reg hsub' hcoord hscalar hterminal
  · right
    let t' := ScalarBoxState_reg.restrictTo t (E.piece k)
      (fun _ hx => by rw [hl] at hx; rw [ht]; exact hx.2)
      (by rw [hl, ht]; rfl) (by rw [hl, ht]; rfl)
    refine ⟨t', ?_, ?_⟩
    · rfl
    · change (ScalarBoxState_reg.restrictTo t (E.piece k)
        (fun _ hx => by rw [hl] at hx; rw [ht]; exact hx.2)
        (by rw [hl, ht]; rfl) (by rw [hl, ht]; rfl)).rank_reg < s.rank_reg
      exact (ScalarBoxState_reg.restrictTo_rank_reg t _ _ _ _).trans_lt hr

#print axioms terminalScalarPiece_restrictTo_reg
#print axioms ScalarPieceSubdivision.exists_restrict_terminal_or_rank_reg

end Hilbert16.ScalarSubdivision
