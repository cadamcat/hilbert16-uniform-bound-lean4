import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.RegularSubdivision.Init.FarContactSubdivision
import Hilbert16.ScalarSubdivision.ComparableUniformBoxForms
import Hilbert16.ScalarSubdivision.PreparedContactFactors
import Hilbert16.ScalarSubdivision.ComparableZeroSubdivision
import Hilbert16.ScalarSubdivision.ContactClockScalar
import Hilbert16.ScalarSubdivision.ContactProfileRegularity
import Hilbert16.ScalarSubdivision.ContactWidth
/-! # Initial forms on signed nearest-pole charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (DefAnn)

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}
    {g : MvPolynomial (Fin (a + 1 + 1)) ℝ}

theorem nearestCenterPiece_displaced_pole_norm_init (P : ScalarIdentityPiece A)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (x : Space (a + 2))
    (k : Fin (F.degree j.val)) :
    ‖(((nearestCenterPiece P (regularPoleBandCenters F j) i).coordinate x).2 : ℂ) -
      poleBandDisplacement F j i k
        (clockBasePoint (nearestCenterPiece P (regularPoleBandCenters F j) i) x)‖ =
      ‖((P.coordinate x).2 : ℂ) - F.pole j.val k (clockBasePoint P x)‖ := by
  simp only [poleBandDisplacement, nearestCenterPiece_clockBasePoint,
    nearestCenterPiece_state, centerDisplacement]
  exact translated_pole_distance _ _ _ _ (stateSign_sign i.2)

theorem nearestCenterPiece_displaced_pole_distance_init (P : ScalarIdentityPiece A)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (x : Space (a + 2))
    (hx : x ∈ (nearestCenterPiece P (regularPoleBandCenters F j) i).region)
    (k : Fin (F.degree j.val)) :
    ((nearestCenterPiece P (regularPoleBandCenters F j) i).coordinate x).2 ≤
      ‖(((nearestCenterPiece P (regularPoleBandCenters F j) i).coordinate x).2 : ℂ) -
        poleBandDisplacement F j i k
          (clockBasePoint (nearestCenterPiece P (regularPoleBandCenters F j) i) x)‖ := by
  rw [nearestCenterPiece_displaced_pole_norm_init, nearestCenterPiece_abs_state P _ i x hx]
  have hnear := nearestCenterPiece_nearest P (regularPoleBandCenters F j) i x hx k.castSucc
  apply hnear.trans
  have hc : (regularPoleBandCenters F j).center k.castSucc (clockBasePoint P x) =
      (F.pole j.val k (clockBasePoint P x)).re := by
    simp [regularPoleBandCenters, Fin.lastCases]
  simpa only [centerDisplacement, hc] using
    real_distance_le_pole_distance (P.coordinate x).2 (F.pole j.val k (clockBasePoint P x))

/-- The fixed prepared pole band of a signed nearest-pole chart, chosen once
before any tolerance. -/
def nearestCenterBand (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) :
    PreparedPoleBand f F j i (poleBandRetainedData F j i (fun k : Fin 0 => Fin.elim0 k)) :=
  (preparedPoleBandWithPrefactors f F j i (fun k : Fin 0 => Fin.elim0 k) (fun k => Fin.elim0 k)).some

end Hilbert16.ScalarSubdivision
