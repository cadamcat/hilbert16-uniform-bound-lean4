import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PhysicalCharts
import Hilbert16.ScalarSubdivision.PhysicalRationalIdentity
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RationalFields
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ShiftedDenominators
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Rational scalar data on the physical pole charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem horizontalClock_denominator_at {d a : ℕ} (A : PolynomialFieldFamily d a)
    (x : Space (a + 2)) (hx : x ∈ (horizontalPiece A).region) :
    (fiberPolynomial (horizontalClockPolynomial A.first)
      (clockBasePoint (horizontalPiece A) x)).eval ((horizontalPiece A).coordinate x).2 ≠ 0 := by
  let p : Space a := fun l => x (Fin.castAdd 2 l)
  let z : Plane := (x (Fin.natAdd a 0), x (Fin.natAdd a 1))
  have heq : Fin.append p (planeCoordinates z) = x := physicalTuple_reconstruction x
  have h := horizontalPiece_denominator_ne A p z (by rwa [heq])
  rw [← heq, clockBasePoint_append]
  have hc : (horizontalPiece A).coordinate (Fin.append p (planeCoordinates z)) = (z.1 + 2, z.2) :=
    horizontalCoordinate_append p z
  rw [hc, fiber_horizontalClockPolynomial]
  simpa only [add_sub_cancel_right] using h

theorem verticalClock_denominator_at {d a : ℕ} (A : PolynomialFieldFamily d a)
    (x : Space (a + 2)) (hx : x ∈ (verticalPiece A).region) :
    (fiberPolynomial (verticalClockPolynomial A.second)
      (clockBasePoint (verticalPiece A) x)).eval ((verticalPiece A).coordinate x).2 ≠ 0 := by
  let p : Space a := fun l => x (Fin.castAdd 2 l)
  let z : Plane := (x (Fin.natAdd a 0), x (Fin.natAdd a 1))
  have heq : Fin.append p (planeCoordinates z) = x := physicalTuple_reconstruction x
  have h := verticalPiece_denominator_ne A p z (by rwa [heq])
  rw [← heq, clockBasePoint_append]
  have hc : (verticalPiece A).coordinate (Fin.append p (planeCoordinates z)) = (z.2 + 2, z.1) :=
    verticalCoordinate_append p z
  rw [hc, fiber_verticalClockPolynomial]
  simpa only [add_sub_cancel_right] using h

/-- The actual signed physical charts supply both positivity and the
complete translated rational scalar identity needed for the prepared
far formula. Source: 09-subdivision.tex:148–174,233–254. -/
theorem nearestCenterPiece_rational_scalar_data {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (f g : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (hR : ∀ p τ u, P.scalar p (τ, u) =
      (fiberPolynomial f (Fin.snoc p τ)).eval u /
        (fiberPolynomial g (Fin.snoc p τ)).eval u)
    (hD : ∀ x ∈ P.region, (fiberPolynomial g (clockBasePoint P x)).eval (P.coordinate x).2 ≠ 0)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) :
    let S := nearestCenterPiece P (regularPoleBandCenters F j) i
    (∀ x ∈ S.region, 0 < (S.coordinate x).2) ∧
      ∀ x ∈ S.region, S.scalar (fun l => x (Fin.castAdd 2 l)) (S.coordinate x) =
        (poleBandNumerator f F j i (clockBasePoint S x)).eval (S.coordinate x).2 /
          (translatedPolynomial (fiberPolynomial g (clockBasePoint S x))
            ((regularPoleBandCenters F j).center i.1 (clockBasePoint S x)) (stateSign i.2)).eval
              (S.coordinate x).2 := by
  refine ⟨?_, ?_⟩
  · exact movingCenterPiece_positive_state P ((regularPoleBandCenters F j).single i.1).value
      (stateSign_sign i.2) (nearestCenterDomain P (regularPoleBandCenters F j) i)
  · intro x hx
    exact poleBandPiece_scalar_rational_at P f g hR F j i x
      (hD x ((nearestCenterDomain P (regularPoleBandCenters F j) i).subset hx))

#print axioms horizontalClock_denominator_at
#print axioms verticalClock_denominator_at
#print axioms nearestCenterPiece_rational_scalar_data

end Hilbert16.ScalarSubdivision
