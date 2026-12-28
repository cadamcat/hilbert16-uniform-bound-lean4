import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedScaledMonomialBounds
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SmallTimeArguments
import Hilbert16.ScalarSubdivision.TimeContactSelection
/-! # Complete contact coverage for normalized prepared scalar profiles -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic parameterBase)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Every normalized coefficient monomial and every common unit argument
participates in the contact cover. The complementary pieces retain the
exact clock and scalar, with the entire profile tuple small. Zero powers
remain ordinary parameters. Source: 09-subdivision.tex:384–401,566–573. -/
theorem preparedScaledContactSubdivision {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    let T := preparedClockPiece P hC hopen Q
    ∃ D : ScalarPieceSubdivision T, ∀ k,
      ((D.piece k).coordinate = T.coordinate ∧ (D.piece k).scalar = T.scalar ∧
        ∀ x ∈ (D.piece k).region,
          ‖(preparedScaledProfiles R Q).value (fun j => x (Fin.castAdd 2 j))
            (T.coordinate x).1 1‖ < δ) ∨
      ∃ j c, scaledPreparedPowers R Q j ≠ 0 ∧ 0 < c ∧
        D.piece k = pureTimeContactPiece T (scaledPreparedMonomials_definable R Q j)
          (scaledPreparedPowers R Q j) c η := by
  dsimp only
  let T := preparedClockPiece P hC hopen Q
  have hbase : ∀ x ∈ T.region, (fun k => x (Fin.castAdd 2 k)) ∈ parameterBase C := by
    intro x hx
    exact ⟨(P.coordinate x).1, by simpa only [clockBasePoint_eq] using hx.2⟩
  obtain ⟨L, hL, hbound⟩ := scaledPreparedMonomials_bounded R hC hopen Q hB hb
  obtain ⟨D, hD⟩ := timeContactSubdivision_with_zero_powers T
    (scaledPreparedMonomials_definable R Q) hbase (scaledPreparedPowers R Q)
    hδ (zero_lt_one.trans_le hL) hη hbound
  refine ⟨D, fun k => ?_⟩
  rcases hD k with hs | hc
  · left
    refine ⟨hs.1, hs.2.1, fun x hx => ?_⟩
    apply pureTimeProfiles_small (scaledPreparedMonomials R Q) (scaledPreparedPowers R Q)
      (fun j => x (Fin.castAdd 2 j)) (T.coordinate x).1 1 hδ
    intro j hj
    have hpos : 0 < Real.rpow (T.coordinate x).1 (scaledPreparedPowers R Q j : ℝ) :=
      Real.rpow_pos_of_pos (T.positive_clock x (D.subset k hx)) _
    rw [abs_mul, abs_of_pos hpos]
    exact hs.2.2 x hx j hj
  · exact Or.inr hc

#print axioms preparedScaledContactSubdivision

end Hilbert16.ScalarSubdivision
