import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PhysicalPoleRational
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # The translated rational identity at actual physical points -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- The signed moving-center chart has the translated rational field at
its actual coordinate image, with the center derivative retained in the
numerator. Source: 09-subdivision.tex:148–174. -/
theorem poleBandPiece_scalar_rational_at {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (f g : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (hR : ∀ p τ u, P.scalar p (τ, u) =
      (fiberPolynomial f (Fin.snoc p τ)).eval u /
        (fiberPolynomial g (Fin.snoc p τ)).eval u)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (x : Space (a + 2))
    (hD : (fiberPolynomial g (clockBasePoint P x)).eval (P.coordinate x).2 ≠ 0) :
    let S := nearestCenterPiece P (regularPoleBandCenters F j) i
    S.scalar (fun l => x (Fin.castAdd 2 l)) (S.coordinate x) =
      (poleBandNumerator f F j i (clockBasePoint S x)).eval (S.coordinate x).2 /
        (translatedPolynomial (fiberPolynomial g (clockBasePoint S x))
          ((regularPoleBandCenters F j).center i.1 (clockBasePoint S x)) (stateSign i.2)).eval
            (S.coordinate x).2 := by
  let S := nearestCenterPiece P (regularPoleBandCenters F j) i
  let p : Space a := fun l => x (Fin.castAdd 2 l)
  let τ := (S.coordinate x).1
  let u := (S.coordinate x).2
  have hb : Fin.snoc p τ = clockBasePoint P x := by
    exact (clockBasePoint_eq P x).symm
  have hden := poleBand_translated_denominator_ne P F j i x hD
  have hd : (fiberPolynomial g (Fin.snoc p τ)).eval
      (((regularPoleBandCenters F j).single i.1).value p τ + stateSign i.2 * u) ≠ 0 := by
    change (fiberPolynomial g (Fin.snoc p τ)).eval
      ((regularPoleBandCenters F j).center i.1 (Fin.snoc p τ) + stateSign i.2 * u) ≠ 0
    rw [hb]
    simpa only [eval_translatedPolynomial] using hden
  have h := poleBandPiece_scalar_rational P f g hR F j i p τ u hd
  rw [hb] at h
  exact h

#print axioms poleBandPiece_scalar_rational_at

end Hilbert16.ScalarSubdivision
