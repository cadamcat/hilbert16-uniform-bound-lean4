import Hilbert16.RegularSubdivision.Init.PoleInitialForms
import Hilbert16.ScalarSubdivision.GlobalPoleData
import Hilbert16.ScalarSubdivision.PolynomialFamily
/-! # Global physical covers by initial scalar normal forms -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (DefAnn)

open Set Hilbert16.Blueprint

/-- A prepared clock piece of a signed nearest-pole chart of a piece whose
scalar is an exact quotient of polynomial fibers.
Source: 09-subdivision.tex:148–232. -/
def PreparedBandPiece {d a : ℕ} {A : PolynomialFieldFamily d a} (Q : ScalarIdentityPiece A) :
    Prop :=
  ∃ (P : ScalarIdentityPiece A) (f g : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (m : ℕ) (earlier : Fin m → Space (a + 1) → ℝ)
    (E : PreparedPoleBand f F j i earlier) (_G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val)),
    (∀ p τ u, P.scalar p (τ, u) =
      (fiberPolynomial f (Fin.snoc p τ)).eval u / (fiberPolynomial g (Fin.snoc p τ)).eval u) ∧
    (∀ x ∈ P.region, (fiberPolynomial g (clockBasePoint P x)).eval (P.coordinate x).2 ≠ 0) ∧
    Q ∈ E.cellPieces (nearestCenterPiece P (regularPoleBandCenters F j) i)

end Hilbert16.ScalarSubdivision
