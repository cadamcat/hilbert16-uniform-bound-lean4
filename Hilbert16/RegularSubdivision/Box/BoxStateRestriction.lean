import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.UniformBoxRestriction
/-! # Inherited absolute bounds and box rank_reg on physical restrictions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Restricting in the same scalar coordinates retains the extension,
the inherited absolute disk bound and the induction rank_reg. -/
def ScalarBoxState_reg.restrictTo (s : ScalarBoxState_reg A) (Q : ScalarIdentityPiece A)
    (hsub : Q.region ⊆ s.piece.region) (hcoord : Q.coordinate = s.piece.coordinate)
    (hscalar : Q.scalar = s.piece.scalar) : ScalarBoxState_reg A where
  piece := Q
  box := UniformBoxForm.restrictTo s.box hsub hcoord hscalar
  M := s.M
  q := s.q
  rationalData := s.rationalData.restrictTo hsub hcoord hscalar
  diskData := s.diskData.restrictTo hsub hcoord hscalar
  rational_definable := s.rational_definable
  order_le := s.order_le
  bounded := s.bounded
  absolute_bound hb := by
    obtain ⟨M, hM, hbound⟩ := s.absolute_bound hb
    exact ⟨M, hM, fun x hx z hz => by rw [hcoord]; exact hbound x (hsub hx) z hz⟩

theorem ScalarBoxState_reg.restrictTo_rank_reg (s : ScalarBoxState_reg A) (Q : ScalarIdentityPiece A)
    (hsub : Q.region ⊆ s.piece.region) (hcoord : Q.coordinate = s.piece.coordinate)
    (hscalar : Q.scalar = s.piece.scalar) :
    (ScalarBoxState_reg.restrictTo s Q hsub hcoord hscalar).rank_reg = s.rank_reg := rfl

/-- Decreasing-rank_reg physical subdivisions remain valid on any open
physical subpiece. Every child retains its own original chart and bound.
Source: 09-subdivision.tex:543–555,566–573. -/
theorem ScalarPieceSubdivision.exists_restrict_rank_reg {P : ScalarIdentityPiece A}
    (D : ScalarPieceSubdivision P) {r : ℕ}
    (hD : ∀ k, ∃ s : ScalarBoxState_reg A, s.piece = D.piece k ∧ s.rank_reg < r)
    (Q : ScalarIdentityPiece A) (hsub : Q.region ⊆ P.region) :
    ∃ E : ScalarPieceSubdivision Q,
      ∀ k, ∃ s : ScalarBoxState_reg A, s.piece = E.piece k ∧ s.rank_reg < r := by
  obtain ⟨E, hE⟩ := D.exists_restrict Q hsub
  refine ⟨E, fun k => ?_⟩
  obtain ⟨l, hl⟩ := hE k
  obtain ⟨s, hs, hr⟩ := hD l
  let t := ScalarBoxState_reg.restrictTo s (intersectScalarPiece s.piece Q)
    (fun _ hx => hx.2) rfl rfl
  refine ⟨t, ?_, ?_⟩
  · change intersectScalarPiece s.piece Q = E.piece k
    rw [hl, hs]
  · exact (ScalarBoxState_reg.restrictTo_rank_reg s _ _ _ _).trans_lt hr

#print axioms ScalarBoxState_reg.restrictTo
#print axioms ScalarBoxState_reg.restrictTo_rank_reg
#print axioms ScalarPieceSubdivision.exists_restrict_rank_reg

end Hilbert16.ScalarSubdivision
