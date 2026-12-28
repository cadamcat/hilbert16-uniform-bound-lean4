import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PhysicalCharts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RationalFields
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ShiftedDenominators
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Exact Euler numerators in the physical and signed pole charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- The initial scalar charts use an Euler clock, so their rational
numerator includes the actual clock coordinate. -/
def clockWeightedPolynomial {a : ℕ} (f : MvPolynomial (Fin (a + 1 + 1)) ℝ) :
    MvPolynomial (Fin (a + 1 + 1)) ℝ :=
  MvPolynomial.X (Fin.last a).castSucc * f

theorem fiber_clockWeightedPolynomial {a : ℕ} (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (v : Space (a + 1)) :
    fiberPolynomial (clockWeightedPolynomial f) v =
      Polynomial.C (v (Fin.last a)) * fiberPolynomial f v := by
  simp only [clockWeightedPolynomial, fiberPolynomial, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X, Fin.snoc_castSucc]

theorem horizontalPiece_scalar_fibers {d a : ℕ} (A : PolynomialFieldFamily d a)
    (p : Space a) (τ u : ℝ) :
    (horizontalPiece A).scalar p (τ, u) =
      (fiberPolynomial (clockWeightedPolynomial (horizontalClockPolynomial A.second))
        (Fin.snoc p τ)).eval u /
      (fiberPolynomial (horizontalClockPolynomial A.first) (Fin.snoc p τ)).eval u := by
  change horizontalScalar A p (τ, u) = _
  rw [horizontalScalar_rational, fiber_clockWeightedPolynomial,
    fiber_horizontalClockPolynomial, fiber_horizontalClockPolynomial]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Fin.snoc_last]

theorem verticalPiece_scalar_fibers {d a : ℕ} (A : PolynomialFieldFamily d a)
    (p : Space a) (τ u : ℝ) :
    (verticalPiece A).scalar p (τ, u) =
      (fiberPolynomial (clockWeightedPolynomial (verticalClockPolynomial A.first))
        (Fin.snoc p τ)).eval u /
      (fiberPolynomial (verticalClockPolynomial A.second) (Fin.snoc p τ)).eval u := by
  change verticalScalar A p (τ, u) = _
  rw [verticalScalar_rational, fiber_clockWeightedPolynomial,
    fiber_verticalClockPolynomial, fiber_verticalClockPolynomial]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Fin.snoc_last]

/-- The prepared numerator is exactly the scalar field numerator on its
signed pole chart, with the center correction retained.
Source: 09-subdivision.tex:148–174. -/
theorem poleBandPiece_scalar_rational {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (f g : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (hR : ∀ p τ u, P.scalar p (τ, u) =
      (fiberPolynomial f (Fin.snoc p τ)).eval u /
        (fiberPolynomial g (Fin.snoc p τ)).eval u)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (p : Space a) (τ u : ℝ)
    (hD : (fiberPolynomial g (Fin.snoc p τ)).eval
      (((regularPoleBandCenters F j).single i.1).value p τ + stateSign i.2 * u) ≠ 0) :
    (nearestCenterPiece P (regularPoleBandCenters F j) i).scalar p (τ, u) =
      (poleBandNumerator f F j i (Fin.snoc p τ)).eval u /
        (translatedPolynomial (fiberPolynomial g (Fin.snoc p τ))
          ((regularPoleBandCenters F j).center i.1 (Fin.snoc p τ)) (stateSign i.2)).eval u := by
  change movingCenterScalar P ((regularPoleBandCenters F j).single i.1).value (stateSign i.2) p (τ, u) = _
  have h := movingCenterScalar_rational P ((regularPoleBandCenters F j).single i.1).value
    (stateSign i.2) p τ u (fiberPolynomial f (Fin.snoc p τ))
    (fiberPolynomial g (Fin.snoc p τ)) (hR p τ _) hD
  simpa only [poleBandNumerator, ClockBandCenter.value, Fin.init_snoc, Fin.snoc_last,
    ClockBandCenters.single] using h

theorem poleBand_translated_denominator_ne {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {g : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (x : Space (a + 2))
    (hD : (fiberPolynomial g (clockBasePoint P x)).eval (P.coordinate x).2 ≠ 0) :
    (translatedPolynomial (fiberPolynomial g (clockBasePoint P x))
      ((regularPoleBandCenters F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
      ((nearestCenterPiece P (regularPoleBandCenters F j) i).coordinate x).2 ≠ 0 := by
  rw [eval_translatedPolynomial, nearestCenterPiece_state]
  have heq : (regularPoleBandCenters F j).center i.1 (clockBasePoint P x) +
      stateSign i.2 * (stateSign i.2 * centerDisplacement P (regularPoleBandCenters F j) i.1 x) =
      (P.coordinate x).2 := by
    unfold centerDisplacement
    rcases stateSign_sign i.2 with hs | hs <;> rw [hs] <;> ring
  rw [heq]
  exact hD

#print axioms horizontalPiece_scalar_fibers
#print axioms verticalPiece_scalar_fibers
#print axioms poleBandPiece_scalar_rational
#print axioms poleBand_translated_denominator_ne

end Hilbert16.ScalarSubdivision
