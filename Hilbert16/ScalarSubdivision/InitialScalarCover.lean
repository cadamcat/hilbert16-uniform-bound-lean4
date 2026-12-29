import Hilbert16.Blueprint.Subdivision.Covers.InitialForms
import Hilbert16.ScalarSubdivision.GlobalPoleData
import Hilbert16.ScalarSubdivision.PoleInitialForms
import Hilbert16.ScalarSubdivision.PolynomialFamily
/-! # Global physical covers by initial scalar normal forms -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- Every polynomial field family has a finite cover by actual scalar
charts in zero, uniform-box or normalized-annulus form. Actual frontiers
cover the omitted ties and preparation boundaries.
Source: 09-subdivision.tex:148–340. -/
theorem exists_initial_scalar_cover
    (hformula : RationalJetFormulaStatement) (hupper : NormalizedRationalUpperBoundStatement)
    {d a : ℕ} (A : PolynomialFieldFamily d a) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ScalarCover A, S.InitialForms ε := by
  classical
  obtain ⟨H⟩ := signedPolynomialFactorizations (horizontalClockPolynomial A.first)
  obtain ⟨V⟩ := signedPolynomialFactorizations (verticalClockPolynomial A.second)
  let S := physicalPoleCover A H.regular V.regular
  have hchildren (k : Fin S.count) : ∃ D : ScalarPieceSubdivision (S.piece k),
      ∀ l, (∀ x ∈ (D.piece l).region,
        (D.piece l).scalar (fun j => x (Fin.castAdd 2 j)) ((D.piece l).coordinate x) = 0) ∨
        (∃ B : UniformBoxForm (D.piece l), B.Certified) ∨ Nonempty (AnnulusForm (D.piece l) ε) := by
    rcases physicalPoleCover_piece A H.regular V.regular k with ⟨j, i, heq⟩ | ⟨j, i, heq⟩
    · change ∃ D : ScalarPieceSubdivision ((physicalPoleCover A H.regular V.regular).piece k), _
      rw [heq]
      exact nearestCenterPiece_initialForms hformula hupper (horizontalPiece A)
        (clockWeightedPolynomial (horizontalClockPolynomial A.second))
        (horizontalPiece_scalar_fibers A) (horizontalClock_denominator_at A)
        H.regular j i (H.halfplanes j.val) hε
    · change ∃ D : ScalarPieceSubdivision ((physicalPoleCover A H.regular V.regular).piece k), _
      rw [heq]
      exact nearestCenterPiece_initialForms hformula hupper (verticalPiece A)
        (clockWeightedPolynomial (verticalClockPolynomial A.first))
        (verticalPiece_scalar_fibers A) (verticalClock_denominator_at A)
        V.regular j i (V.halfplanes j.val) hε
  choose D hD using hchildren
  refine ⟨assembledCover S D, fun k => ?_⟩
  obtain ⟨j, l, heq⟩ := assembledCover_piece S D k
  rw [heq]
  exact hD j l

theorem rational_scalar_subdivision_of_rational_bounds
    (hformula : RationalJetFormulaStatement) (hupper : NormalizedRationalUpperBoundStatement)
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℕ, ∃ A : PolynomialFieldFamily d a, ∃ S : ScalarCover A, S.InitialForms ε := by
  obtain ⟨S, hS⟩ := exists_initial_scalar_cover hformula hupper (polynomialFieldFamily d) hε
  exact ⟨_, polynomialFieldFamily d, S, hS⟩

end Hilbert16.ScalarSubdivision
