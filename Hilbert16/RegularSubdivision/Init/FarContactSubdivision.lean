import Hilbert16.RegularSubdivision.Init.UniformAllSmallFar
import Hilbert16.ScalarSubdivision.FarProfileSubdivision
/-! # Complete far subdivisions into normalized annuli and contact charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (DefAnn)

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem ScalarPieceSubdivision.exists_refine_property_init {P : ScalarIdentityPiece A}
    (D : ScalarPieceSubdivision P) (property : ScalarIdentityPiece A → Prop)
    (hchildren : ∀ k, ∃ E : ScalarPieceSubdivision (D.piece k), ∀ l, property (E.piece l)) :
    ∃ R : ScalarPieceSubdivision P, ∀ k, property (R.piece k) := by
  classical
  choose E hE using hchildren
  obtain ⟨R, hR⟩ := D.exists_compose E
  refine ⟨R, fun k => ?_⟩
  obtain ⟨j, l, hk⟩ := hR k
  rw [hk]
  exact hE j l

variable {m : ℕ} {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    {F : RegularPolynomialFactorizations g} {j : OpenPoleBand F}
    {i : Fin (poleBandCenterCount F j) × Bool} {earlier : Fin m → Space (a + 1) → ℝ}

def PreparedPoleBand.IsFarContactChild_init
    (E : PreparedPoleBand f F j i (poleBandRetainedData F j i earlier))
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
        poleBandCoefficients f F j i r (clockBasePoint P x) ≠ 0 ∧ E.FarProfilesSmall P c b r μ x

end Hilbert16.ScalarSubdivision
