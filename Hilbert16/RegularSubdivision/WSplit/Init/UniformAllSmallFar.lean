import Hilbert16.RegularSubdivision.WSplit.Init.Tags
import Hilbert16.RegularSubdivision.WSplit.FarPreparedScalar
import Hilbert16.RegularSubdivision.Init.UniformAllSmallFar
import Hilbert16.RegularSubdivision.WSplit.Init.ClockSmallFactors
import Hilbert16.RegularSubdivision.WSplit.PreparedAllSmallRegularity
/-! # One profile tolerance for every prepared far alternative -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (DefAnn)

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def PreparedPoleBand_w.IsAllSmallFarChild_init
    (E : PreparedPoleBand_w f F j i (poleBandRetainedData_w F j i earlier))
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (r : Fin (max f.totalDegree g.totalDegree + 1))
    (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
      (max f.totalDegree g.totalDegree))) → Bool) (H δ : ℝ) (Q : ScalarIdentityPiece A) : Prop :=
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)
  let large := poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b
  Q.coordinate = T.coordinate ∧ Q.scalar = T.scalar ∧
    Q.region ⊆ (farRadiusPiece T (E.physicalRadiusFamily P c) H b).region ∧
    (∀ x ∈ Q.region, poleBandCoefficients_w f F j i r (clockBasePoint P x) ≠ 0) ∧
    ∀ x ∈ Q.region,
      ‖(E.allSmallProfiles c.val r large).value (fun l => x (Fin.castAdd 2 l))
        (Q.coordinate x).1 (Q.coordinate x).2‖ < δ

end Hilbert16.ScalarSubdivision
