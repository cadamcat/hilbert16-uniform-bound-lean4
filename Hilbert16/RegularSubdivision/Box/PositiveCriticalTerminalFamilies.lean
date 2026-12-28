import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.SelectedLargeRadiusTerminalResponses
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.CenterSignSubdivision
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.NearCenterClockPieces
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedLargeRadiusDomains
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
/-! # Large-radius terminals in the fixed full critical preparation -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily)

variable {d a m M q n : ℕ} {A : PolynomialFieldFamily d a}
    {P S : ScalarIdentityPiece A} {B : UniformBoxForm P} {θ : ℝ}

theorem RegularCriticalBranch.positive_signedNear_restriction_reg
    (C : RegularCriticalBranch P B n θ)
    (hsub : S.region ⊆ P.region) (hcoord : S.coordinate = P.coordinate)
    (hscalar : S.scalar = P.scalar) (ν : ℝ) :
    let L := signedNearCenterPiece S C.center ν (stateSign_sign true)
    L.region ⊆ C.positiveCenterPiece.region ∧
      L.coordinate = C.positiveCenterPiece.coordinate ∧
      L.scalar = C.positiveCenterPiece.scalar := by
  dsimp only
  have hclock : clockBasePoint S = clockBasePoint P := clockBasePoint_eq_of_coordinate_eq hcoord
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change x ∈ P.region ∧ clockBasePoint P x ∈ C.center.base ∧
      0 < 1 * ((P.coordinate x).2 - C.center.center (clockBasePoint P x))
    refine ⟨hsub hx.1.1.1, ?_, ?_⟩
    · simpa only [hclock, singletonClockBandCenters] using hx.1.1.2
    · have hpos := (signedNearCenterPiece_state_bounds S C.center ν (stateSign_sign true) hx).1
      rwa [signedNearCenterPiece_coordinate, hcoord, hclock] at hpos
  · funext x
    rw [signedNearCenterPiece_coordinate, C.positiveCenterPiece_coordinate, hcoord, hclock]
    simp only [stateSign, ↓reduceIte, one_mul]
  · funext p z
    rcases z with ⟨τ, u⟩
    rw [signedNearCenterPiece_scalar, hscalar]
    rfl

variable {C : RegularCriticalBranch P B n θ} {R : RationalScalarData P M q}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The complete original critical preparation supplies its actual
normalized positive projection, including the same complex unit domains
and Euler clock, on every large-radius terminal response.
Source: 09-subdivision.tex:433–470,566–573. -/
theorem FullCriticalPreparation.positive_largeRadius_terminal_family_reg
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (hsub : S.region ⊆ P.region) (hcoord : S.coordinate = P.coordinate)
    (hscalar : S.scalar = P.scalar) (ν : ℝ) {ρ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center ν
      (stateSign_sign true)) ρ)
    (hbase : D.base = C.center.base)
    (hR : ((R.restrictTo hsub hcoord hscalar).signedNear C.center ν
      (stateSign_sign true)).DefinableOn D.base)
    (hNbase : ∀ v ∈ D.base, ((R.restrictTo hsub hcoord hscalar).signedNear C.center ν
      (stateSign_sign true)).numerator v ≠ 0)
    (E : ∀ c, RealComplexStrongUnits (F.prepared c).unit)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    let L := signedNearCenterPiece S C.center ν (stateSign_sign true)
    ∃ r η κ : ℝ, 0 < r ∧ r ≤ ρ / 2 ∧ 0 < η ∧ η ≤ r ∧ 0 < κ ∧
      ∀ c : OpenClockCell F.partition, ∃ T : ScalarIdentityPiece A,
        T.region = L.region ∩ C.preparedLargeRadiusRegion (F.partition.cell c.val) δ r ∧
        T.coordinate = (preparedClockPiece L (F.partition.definableCell c.val)
          c.property (F.prepared c.val)).coordinate ∧
        T.scalar = (preparedClockPiece L (F.partition.definableCell c.val)
          c.property (F.prepared c.val)).scalar ∧
        (∀ x ∈ L.region, clockBasePoint L x ∈ F.partition.cell c.val →
          δ < C.radius (clockBasePoint P x) →
          |C.center.center (clockBasePoint P x) - (P.coordinate x).2| < η →
          (∀ j : Fin (n + 1), j ≠ 0 →
            ‖iteratedDeriv j.val (B.extension (fun k => x (Fin.castAdd 2 k))
              (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ <
                κ * B.scale (fun k => x (Fin.castAdd 2 k)) (P.coordinate x).1) →
          x ∈ T.region) ∧
        ∃ G : ScalarPieceSubdivision T, ∀ k, RegBox (G.piece k) ε := by
  let L := signedNearCenterPiece S C.center ν (stateSign_sign true)
  let Rs := (R.restrictTo hsub hcoord hscalar).signedNear C.center ν (stateSign_sign true)
  have hN : ∀ x ∈ L.region, Rs.numerator (clockBasePoint L x) ≠ 0 :=
    fun x hx => hNbase _ (D.base_actual x hx)
  obtain ⟨hL, hLcoord, hLscalar⟩ := C.positive_signedNear_restriction_reg hsub hcoord hscalar ν
  obtain ⟨r, η, κ, hr, hrρ, hη, hηr, hκ, hresponse⟩ :=
    C.selected_largeRadius_terminal_response_reg hL hLcoord hLscalar Rs D hN hNbase hδ
      (m := signedNormalizationCount M q + (signedNormalizationCount M q + m))
  refine ⟨r, η, κ, hr, hrρ, hη, hηr, hκ, fun c => ?_⟩
  have hV : F.partition.cell c.val ⊆ C.center.base :=
    fun v hv => ((F.partition.cover v).mpr ⟨c.val, hv⟩).1
  have hVD : F.partition.cell c.val ⊆ D.base := fun v hv => hbase.symm ▸ hV hv
  have hRcell : Rs.DefinableOn (F.partition.cell c.val) :=
    ⟨fun k => globallySubanalyticOn_mono (hR.1 k) (F.partition.definableCell c.val) hVD,
      fun k => globallySubanalyticOn_mono (hR.2 k) (F.partition.definableCell c.val) hVD⟩
  let N := F.actualSignedNormalizedProjection hsub hcoord hscalar ν true D hN c.val
  let EN := F.actualSignedNormalizedProjection_units hsub hcoord hscalar ν true D hN c.val (E c.val)
  exact hresponse (jointSignedNormalizedEarlier R C.center earlier) (F.partition.cell c.val)
    hV hVD (F.partition.definableCell c.val) c.property (F.prepared c.val) hRcell N EN ε hε

#print axioms RegularCriticalBranch.positive_signedNear_restriction_reg
#print axioms FullCriticalPreparation.positive_largeRadius_terminal_family_reg

end Hilbert16.ScalarSubdivision
