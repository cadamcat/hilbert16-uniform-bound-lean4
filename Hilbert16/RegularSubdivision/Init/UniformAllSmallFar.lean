import Hilbert16.RegularSubdivision.Init.Tags
import Hilbert16.ScalarSubdivision.FarPreparedScalar
import Hilbert16.RegularSubdivision.Init.ClockSmallFactors
import Hilbert16.ScalarSubdivision.ResonanceMargins
import Hilbert16.RegularSubdivision.Box.AnnulusRoomSubdivision
import Hilbert16.ScalarSubdivision.PreparedAllSmallRegularity
/-! # One profile tolerance for every prepared far alternative -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (DefAnn)

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def PreparedPoleBand.IsAllSmallFarChild_init
    (E : PreparedPoleBand f F j i (poleBandRetainedData F j i earlier))
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (r : Fin (max f.totalDegree g.totalDegree + 1))
    (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
      (max f.totalDegree g.totalDegree))) → Bool) (H δ : ℝ) (Q : ScalarIdentityPiece A) : Prop :=
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)
  let large := poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b
  Q.coordinate = T.coordinate ∧ Q.scalar = T.scalar ∧
    Q.region ⊆ (farRadiusPiece T (E.physicalRadiusFamily P c) H b).region ∧
    (∀ x ∈ Q.region, poleBandCoefficients f F j i r (clockBasePoint P x) ≠ 0) ∧
    ∀ x ∈ Q.region,
      ‖(E.allSmallProfiles c.val r large).value (fun l => x (Fin.castAdd 2 l))
        (Q.coordinate x).1 (Q.coordinate x).2‖ < δ

end Hilbert16.ScalarSubdivision
