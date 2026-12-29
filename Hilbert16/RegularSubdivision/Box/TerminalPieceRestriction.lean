import Hilbert16.RegularSubdivision.Box.BoxStateRestriction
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

end Hilbert16.ScalarSubdivision
