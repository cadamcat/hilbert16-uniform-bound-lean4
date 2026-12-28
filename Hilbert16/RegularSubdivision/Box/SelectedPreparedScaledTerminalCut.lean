import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.CompactStateTerminalRooms
import Hilbert16.RegularSubdivision.Box.StateTerminalRooms
import Hilbert16.RegularSubdivision.Box.TerminalRoomSubdivision
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.RegularRooms
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRationalTimeProfiles
import Hilbert16.ScalarSubdivision.PreparedScaledDerivativeBaselines
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledCoefficientRegularity
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateFieldDerivatives
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.TerminalStateProfiles
/-! # Mixed terminal cuts of selected normalized prepared rational fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic GloballySubanalyticOn)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- A selected normalized state-derivative margin gives actual terminal
pieces containing every sufficiently small profile. A finite compact
cover supplies both nonvanishing and simple-root alternatives before the
final profile tolerance. Source: 09-subdivision.tex:365–401. -/
theorem exists_selectedPreparedScaledTerminalCut_reg {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {B ρ₀ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ₀)
    {K₀ : Set (Space ((M + 1) + (q + 1) + 1))} (hK₀ : IsCompact K₀)
    (hregular : ∀ v ∈ K₀, rationalStateDenominator M q (complexify v) ≠ 0)
    (hactual : ∀ x ∈ P.region, R.coefficientState x ∈ K₀)
    {ν : ℝ} (hν : 0 < ν)
    (hmargin : ∀ x ∈ preparedClockRegion P C,
      ν ≤ |deriv (fun z : ℝ => (R.numerator (clockBasePoint P x)).eval z /
        (R.denominator (clockBasePoint P x)).eval z) (P.coordinate x).2|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ S : ScalarIdentityPiece A,
      S.region ⊆ preparedClockRegion P C ∧
      S.coordinate = (preparedClockPiece P hC hopen Q).coordinate ∧
      S.scalar = (preparedClockPiece P hC hopen Q).scalar ∧
      (∀ x ∈ preparedClockRegion P C,
        ‖(preparedScaledProfiles R Q).value (fun j => x (Fin.castAdd 2 j))
          ((preparedClockPiece P hC hopen Q).coordinate x).1 1‖ < δ → x ∈ S.region) ∧
      ∃ D : ScalarPieceSubdivision S, ∀ j, RegBox (D.piece j) ε := by
  obtain ⟨δ₀, hδ₀, K, hK, F, hF, hKD, hm, hbaseline⟩ :=
    preparedScaled_derivative_baseline R hC hopen Q E hB hb hs hK₀ hregular hactual hν hmargin
  have hc : 0 < ν / E.scaleClockQuotient.bound / 2 :=
    half_pos (div_pos hν (zero_lt_one.trans_le E.scaleClockQuotient.bound_one))
  obtain ⟨δ₁, hδ₁, hδ₁ε, count, rooms, hcover⟩ :=
    exists_compactStateTerminalRooms_reg F hK hKD hc hm hε
  let T := preparedClockPiece P hC hopen Q
  let X := preparedScaledProfiles R Q
  let ordinary := preparedScaledOrdinary R Q
  have ho : ∀ k, GloballySubanalyticOn T.region (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k) :=
    preparedScaledOrdinary_definable R hC Q
  have hx : ∀ k : Fin X.count, GloballySubanalyticOn T.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))) :=
    preparedScaledProfiles_coefficient_definable R hC Q
  have hid (x : Space (a + 2)) (hx : x ∈ T.region) :
      T.scalar (fun j => x (Fin.castAdd 2 j)) (T.coordinate x) =
        preparedScaledAmplitude R Q (fun j => x (Fin.castAdd 2 j)) *
          Real.rpow (T.coordinate x).1 (preparedScaledPower R Q : ℝ) *
          stateFieldValue F (ordinary (fun j => x (Fin.castAdd 2 j)))
            (X.value (fun j => x (Fin.castAdd 2 j)) (T.coordinate x).1 1) (T.coordinate x).2 := by
    change T.scalar _ (T.coordinate x) = _ * _ * (F.value _).re
    rw [hF]
    exact (preparedScaledSplit_scalar_identity R hC hopen Q E hx).2
  obtain ⟨S, hS, hcoord, hscalar, D, hD⟩ := terminalRoomSubdivision_reg T X (fun _ => rfl) F rooms
    ordinary ho hx (preparedScaledAmplitude R Q)
    (fun x hx => (preparedScaledSplit_scalar_identity R hC hopen Q E hx).1)
    (preparedScaledPower R Q) hid
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, (min_le_right _ _).trans hδ₁ε,
    S, ?_, hcoord, hscalar, ?_, D, hD⟩
  · intro x hx
    have hxS : x ∈ T.region ∧ ∃ k, complexify (terminalStateArguments T ordinary X x) ∈
        Metric.ball (rooms k).center (rooms k).radius :=
      Eq.mp (congrArg (fun U : Set (Space (a + 2)) => x ∈ U) hS) hx
    exact hxS.1
  · intro x hx hsmall
    have hq := hbaseline x hx (hsmall.trans_le (min_le_left _ _))
    obtain ⟨k, hk⟩ := hcover
      (ordinary (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2) hq
      (X.value (fun j => x (Fin.castAdd 2 j)) (T.coordinate x).1 1)
      (hsmall.trans_le (min_le_right _ _))
    exact Eq.mpr (congrArg (fun U : Set (Space (a + 2)) => x ∈ U) hS) ⟨hx, k, hk⟩

#print axioms exists_selectedPreparedScaledTerminalCut_reg

end Hilbert16.ScalarSubdivision
