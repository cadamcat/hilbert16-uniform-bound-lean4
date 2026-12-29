import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.RegularSubdivision.Box.BoxRecursion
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

end Hilbert16.ScalarSubdivision
