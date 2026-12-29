import Hilbert16.Blueprint.Controls
import Hilbert16.RegularSubdivision.WSplit.PreparedAllSmallProfiles
import Hilbert16.ScalarSubdivision.PreparedAllSmallRegularity
/-! # Regular actual argument tuples for prepared annulus rooms -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn parameterBase)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand_w.allSmallProfiles_coefficient_definable
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool)
    (k : Fin (E.allSmallProfiles c.val r large).count) :
    GloballySubanalyticOn (preparedClockRegion P (E.preparation.cell c.val))
      (fun x => (E.allSmallProfiles c.val r large).coefficient k (fun l => x (Fin.castAdd 2 l))) := by
  let Q := E.preparation.prepared c.val
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property Q
  have hbase : ∀ x ∈ T.region,
      (fun l => x (Fin.castAdd 2 l)) ∈ parameterBase (E.preparation.cell c.val) := by
    intro x hx
    exact ⟨(P.coordinate x).1, by simpa only [clockBasePoint_eq] using hx.2⟩
  have hQ (k) := scalarParameterFunction_definable T (Q.coefficientDefinable k) hbase
  have hC (k) := scalarParameterFunction_definable T (E.contactCoefficient_definable c.val k) hbase
  have hz : GloballySubanalyticOn T.region (fun _ => (0 : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn T.region_definable
      (0 : MvPolynomial (Fin (a + 2)) ℝ)
  dsimp only [PreparedPoleBand_w.allSmallProfiles, appendScalarProfiles, pureTimeProfiles,
    PreparedPoleBand_w.numeratorProfiles, Hilbert16.ScalarSubdivision.numeratorProfiles,
    PreparedPoleBand_w.poleProfiles, Hilbert16.ScalarSubdivision.poleProfiles] at k ⊢
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · by_cases h : E.contactPower c.val k = 0
    · simp only [Fin.append_left, h, ↓reduceIte]
      exact hz
    · simp only [Fin.append_left, h, ↓reduceIte]
      exact hC k
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [Fin.append_right, Fin.append_left]
      exact globallySubanalyticOn_div (hQ (poleBandCoefficientSlot_w f F j m (nonleadingIndex r k)))
        (hQ (poleBandCoefficientSlot_w f F j m r))
    · cases h : large k
      · simp only [Fin.append_right, h, Bool.false_eq_true, ↓reduceIte]
        exact globallySubanalyticOn_inv (hQ (poleBandRadiusSlot_w f F j m (Sum.inl k)))
      · simp only [Fin.append_right, h, ↓reduceIte]
        exact hQ (poleBandRadiusSlot_w f F j m (Sum.inl k))

end Hilbert16.ScalarSubdivision
