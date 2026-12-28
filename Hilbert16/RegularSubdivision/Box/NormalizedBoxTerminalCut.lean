import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.PreparedFirstJetTerminalCut
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CompactRealRationalCoefficients
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.NormalizedRationalBoxJets
import Hilbert16.ScalarSubdivision.NormalizedScaledCoefficientData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRationalJetRegularity
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledCoefficientRegularity
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Terminal cuts for actual rational scalar boxes of order at most one -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q l : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

/-- An actual rational box of order at most one admits finite terminal
pieces on every sufficiently small profile. Its numerator may have any
fixed degree: the actual box and rational jet identities supply the
normalized first-jet margin before the final profile tolerance is chosen.
Source: 09-subdivision.tex:355–401. -/
theorem RationalDiskData.normalized_box_order_le_one_terminal_cut_reg
    (D : RationalDiskData R ρ) (T : UniformBoxForm P) (horder : T.order ≤ 1)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hNbase : ∀ v ∈ D.base, R.numerator v ≠ 0)
    (u : Space (a + 1) → Fin l → ℂ) (hlq : l ≤ q) {B : ℝ} (hB : 0 ≤ B)
    (hroom : 2 * ρ * B ≤ 1 / 2)
    (hfactor : ∀ v ∈ D.base, (normalizedRationalDenominator (R.denominator v)).map Complex.ofRealHom =
      inversePolePolynomial (u v))
    (hu : ∀ v ∈ D.base, ∀ k, ‖u v k‖ ≤ B)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C}) (hCD : C ⊆ D.base)
    (hR : R.DefinableOn C)
    (Q : PreparedFamily C (D.normalizedData hN).preparationData) (E : RealComplexStrongUnits Q.unit)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ S : ScalarIdentityPiece A,
      S.region ⊆ preparedClockRegion P C ∧
      S.coordinate = (preparedClockPiece P hC hopen Q).coordinate ∧
      S.scalar = (preparedClockPiece P hC hopen Q).scalar ∧
      (∀ x ∈ preparedClockRegion P C,
        ‖(preparedScaledProfiles (D.normalizedData hN) Q).value (fun j => x (Fin.castAdd 2 j))
          ((preparedClockPiece P hC hopen Q).coordinate x).1 1‖ < δ → x ∈ S.region) ∧
      ∃ F : ScalarPieceSubdivision S, ∀ j, RegBox (F.piece j) ε := by
  obtain ⟨c, hc, hsum⟩ :=
    D.normalized_firstJet_lower_bound_of_box_order_le_one hN T horder u hB hroom hfactor hu
  obtain ⟨L, hL, hcoef⟩ := D.normalizedData_coefficients_bounded hN hNbase u hB hfactor hu
  obtain ⟨hK, hreg, hactual⟩ := D.normalizedData_compact_regular hN u hlq hB hroom hfactor hu
  exact exists_preparedFirstJetTerminalCut_reg (D.normalizedData hN) hC hopen
    (D.normalizedData_definable hN hC hR) Q E hL
    (fun v hv => hcoef v (hCD hv)) (fun x hx => (D.state_small x hx.1).le)
    hK hreg hactual hc (fun x hx => hsum x hx.1) hε

#print axioms RationalDiskData.normalized_box_order_le_one_terminal_cut_reg

end Hilbert16.ScalarSubdivision
