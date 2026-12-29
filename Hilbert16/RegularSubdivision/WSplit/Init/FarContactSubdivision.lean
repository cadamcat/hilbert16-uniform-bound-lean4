import Hilbert16.RegularSubdivision.WSplit.Init.UniformAllSmallFar
import Hilbert16.RegularSubdivision.WSplit.FarProfileSubdivision
import Hilbert16.RegularSubdivision.Init.FarContactSubdivision
/-! # Complete far subdivisions into normalized annuli and contact charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (DefAnn)

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

variable {m : ℕ} {f g : PolyFamily_w (a + 1)}
    {F : RegularPolynomialFactorizations_w g} {j : OpenPoleBand_w F}
    {i : Fin (poleBandCenterCount_w F j) × Bool} {earlier : Fin m → Space (a + 1) → ℝ}

def PreparedPoleBand_w.IsFarContactChild_init
    (E : PreparedPoleBand_w f F j i (poleBandRetainedData_w F j i earlier))
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
      (max f.totalDegree g.totalDegree))) → Bool) (η μ : ℝ) (Q : ScalarIdentityPiece A) : Prop :=
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)
  ∃ l s r, E.contactPower c.val l ≠ 0 ∧ 0 < s ∧
    let C := pureTimeContactPiece T (E.contactCoefficient_definable c.val l)
      (E.contactPower c.val l) s η
    Q.coordinate = C.coordinate ∧ Q.scalar = C.scalar ∧ Q.region ⊆ C.region ∧
      ∀ x ∈ Q.region,
        poleBandCoefficients_w f F j i r (clockBasePoint P x) ≠ 0 ∧ E.FarProfilesSmall P c b r μ x

end Hilbert16.ScalarSubdivision
