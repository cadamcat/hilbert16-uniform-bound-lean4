import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.CriticalLowerCoefficientThresholds
import Hilbert16.RegularSubdivision.Box.LargeRadiusTerminalResponses
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientScaleRadius
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedCriticalRadius
import Hilbert16.ScalarSubdivision.PreparedLargeRadiusDomains
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Large-radius terminal coverage from actual lower jets -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a m M q n : ℕ} {A : PolynomialFieldFamily d a}
    {P L : ScalarIdentityPiece A} {B : UniformBoxForm P} {θ : ℝ}

namespace RegularCriticalBranch

/-- Uniform lower-jet and tracking cutoffs put every selected large-radius
point in an actual terminal subdivision using the previously fixed
preparations. No bound on the constant coefficient is supplied.
Source: 09-subdivision.tex:420–431,454–465,566–573. -/
theorem selected_largeRadius_terminal_response_reg (C : RegularCriticalBranch P B n θ)
    (hL : L.region ⊆ C.positiveCenterPiece.region)
    (hcoord : L.coordinate = C.positiveCenterPiece.coordinate)
    (hscalar : L.scalar = C.positiveCenterPiece.scalar)
    (R : RationalScalarData L M q) {ρ : ℝ} (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ L.region, R.numerator (clockBasePoint L x) ≠ 0)
    (hNbase : ∀ v ∈ D.base, R.numerator v ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r η κ : ℝ, 0 < r ∧ r ≤ ρ / 2 ∧ 0 < η ∧ η ≤ r ∧ 0 < κ ∧
      ∀ (earlier : Fin m → Space (a + 1) → ℝ) (V : Set (Space (a + 1)))
        (hV : V ⊆ C.center.base) (hVD : V ⊆ D.base) (hdef : GloballySubanalytic V)
        (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
        (Q : PreparedFamily V (C.preparationData earlier)) (hR : R.DefinableOn V)
        (N : PreparedFamily V (D.normalizedData hN).preparationData)
        (E : RealComplexStrongUnits N.unit) (ε : ℝ), 0 < ε →
        ∃ T : ScalarIdentityPiece A,
          T.region = L.region ∩ C.preparedLargeRadiusRegion V δ r ∧
          T.coordinate = (preparedClockPiece L hdef hopen N).coordinate ∧
          T.scalar = (preparedClockPiece L hdef hopen N).scalar ∧
          (∀ x ∈ L.region, clockBasePoint L x ∈ V →
            δ < C.radius (clockBasePoint P x) →
            |C.center.center (clockBasePoint P x) - (P.coordinate x).2| < η →
            (∀ j : Fin (n + 1), j ≠ 0 →
              ‖iteratedDeriv j.val (B.extension (fun k => x (Fin.castAdd 2 k))
                (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ <
                  κ * B.scale (fun k => x (Fin.castAdd 2 k)) (P.coordinate x).1) →
            x ∈ T.region) ∧
          ∃ F : ScalarPieceSubdivision T, ∀ k, RegBox (F.piece k) ε := by
  obtain ⟨r, hr, hrρ, hterminal⟩ :=
    C.exists_largeRadiusTerminalResponse_reg hL hcoord hscalar R D hN hNbase hδ (m := m)
  obtain ⟨η₀, κ, hη₀, hκ, hcoefficients⟩ := C.positive_balanceRadius_thresholds_reg (half_pos hδ)
  refine ⟨r, min η₀ r, κ, hr, hrρ, lt_min hη₀ hr, min_le_right _ _, hκ, ?_⟩
  intro earlier V hV hVD hdef hopen Q hR N E ε hε
  obtain ⟨T, hregion, hcoordinate, hfield, F, hF⟩ :=
    hterminal earlier V hV hVD hdef hopen Q hR N E ε hε
  refine ⟨T, hregion, hcoordinate, hfield, ?_, F, hF⟩
  intro x hx hbase hlarge hnear hsmall
  have hxP : x ∈ P.region := (hL hx).1
  have hclock : clockBasePoint L x = clockBasePoint C.positiveCenterPiece x :=
    congrFun (clockBasePoint_eq_of_coordinate_eq hcoord) x
  have hclockP : clockBasePoint C.positiveCenterPiece x = clockBasePoint P x :=
    (C.positiveCenterPiece_clockBasePoint x).symm
  have hq : clockBasePoint P x ∈ C.center.base := by
    rw [hclock, hclockP] at hbase
    exact hV hbase
  have hcoeff := hcoefficients x hxP hq (hnear.trans_le (min_le_left _ _)) hsmall
  rw [hregion]
  refine ⟨hx, ⟨hL hx, ?_⟩, ?_, ?_, ?_⟩
  · rwa [← hclock]
  · rwa [hclockP]
  · intro j hj
    rw [hclockP]
    exact hcoeff j hj
  · rw [C.positiveCenterPiece_coordinate]
    rw [abs_sub_comm]
    exact hnear.trans_le (min_le_right _ _)

end RegularCriticalBranch

#print axioms RegularCriticalBranch.selected_largeRadius_terminal_response_reg

end Hilbert16.ScalarSubdivision
