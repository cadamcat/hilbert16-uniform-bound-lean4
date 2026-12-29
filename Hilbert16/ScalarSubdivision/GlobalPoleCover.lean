import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.ShiftedDenominators
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PhysicalCover
/-! # A global physical nearest-pole cover with actual new frontiers -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

def physicalPoleSubdivisions {d a : ℕ} (A : PolynomialFieldFamily d a)
    (H : RegularPolynomialFactorizations (horizontalClockPolynomial A.first))
    (V : RegularPolynomialFactorizations (verticalClockPolynomial A.second)) :
    ∀ j, ScalarPieceSubdivision ((physicalCover A).piece j) := by
  change ∀ j : Fin 2, ScalarPieceSubdivision (![horizontalPiece A, verticalPiece A] j)
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact polePieceSubdivision (horizontalPiece A) H (horizontalPiece_nonzero_clock_fiber A)
  · refine Fin.cases ?_ (fun k => Fin.elim0 k) k
    exact polePieceSubdivision (verticalPiece A) V (verticalPiece_nonzero_clock_fiber A)

/-- All nonsingular physical points are covered, including omitted clock
graphs, state ties and zero displacements on actual new frontiers.
Source: 09-subdivision.tex:148–174,657–681. -/
def physicalPoleCover {d a : ℕ} (A : PolynomialFieldFamily d a)
    (H : RegularPolynomialFactorizations (horizontalClockPolynomial A.first))
    (V : RegularPolynomialFactorizations (verticalClockPolynomial A.second)) : ScalarCover A :=
  assembledCover (physicalCover A) (physicalPoleSubdivisions A H V)

end Hilbert16.ScalarSubdivision
