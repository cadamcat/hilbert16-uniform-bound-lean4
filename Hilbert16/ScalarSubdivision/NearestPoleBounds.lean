import Hilbert16.ScalarSubdivision.NearestCharts
/-! # Pole-distance bounds on the actual nearest-center charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic)

theorem nearestCenterPiece_state {d a q : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (C : ClockBandCenters a q) (i : Fin q × Bool)
    (x : Space (a + 2)) :
    ((nearestCenterPiece P C i).coordinate x).2 = stateSign i.2 * centerDisplacement P C i.1 x := by
  change stateSign i.2 * ((P.coordinate x).2 -
      C.center i.1 (Fin.snoc (fun k => x (Fin.castAdd 2 k)) (P.coordinate x).1)) =
    stateSign i.2 * ((P.coordinate x).2 - C.center i.1 (clockBasePoint P x))
  rw [clockBasePoint_eq]

theorem nearestCenterPiece_abs_state {d a q : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (C : ClockBandCenters a q) (i : Fin q × Bool)
    (x : Space (a + 2)) (hx : x ∈ (nearestCenterPiece P C i).region) :
    ((nearestCenterPiece P C i).coordinate x).2 = |centerDisplacement P C i.1 x| := by
  have hpos := movingCenterPiece_positive_state P (C.single i.1).value (stateSign_sign i.2)
    (nearestCenterDomain P C i) x hx
  change 0 < ((nearestCenterPiece P C i).coordinate x).2 at hpos
  rw [nearestCenterPiece_state] at hpos ⊢
  exact positive_signed_state_eq_abs (stateSign i.2) (P.coordinate x).2
    (C.center i.1 (clockBasePoint P x)) (stateSign_sign i.2) hpos

end Hilbert16.ScalarSubdivision
