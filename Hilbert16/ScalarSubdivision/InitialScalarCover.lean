import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.Covers.InitialForms
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.GlobalPoleCover
import Hilbert16.ScalarSubdivision.GlobalPoleData
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.PhysicalCharts
import Hilbert16.ScalarSubdivision.PhysicalPoleRational
import Hilbert16.ScalarSubdivision.PhysicalScalarData
import Hilbert16.ScalarSubdivision.PoleInitialForms
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialFamily
import Hilbert16.ScalarSubdivision.RationalJetFormulaGoal
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ShiftedDenominators
import Hilbert16.ScalarSubdivision.SignedPoles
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

#print axioms exists_initial_scalar_cover
#print axioms rational_scalar_subdivision_of_rational_bounds

end Hilbert16.ScalarSubdivision
