import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.CriticalLowerCoefficientThresholds
import Hilbert16.RegularSubdivision.Box.TerminalChildStep
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.LargeScaleRadius
import Hilbert16.ScalarSubdivision.NearCenterClockPieces
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedCriticalRadius
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
/-! # Large-scale cell points inside a signed-near terminal piece -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily)

variable {d a n m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {earlier : Fin m → Space (a + 1) → ℝ}

/-- A positive-center point inside the original chart, with centered state
below the signed-near width, lies in the positive signed-near piece.
Source: 09-subdivision.tex:158–174,433–465. -/
theorem positiveCenter_smallState_mem_signedNear_reg
    (C : RegularCriticalBranch P B n θ)
    {S : ScalarIdentityPiece A} (hcoord : S.coordinate = P.coordinate)
    {ν : ℝ} {x : Space (a + 2)}
    (hxS : x ∈ S.region)
    (hxC : x ∈ C.positiveCenterPiece.region)
    (hnear : |(C.positiveCenterPiece.coordinate x).2| < ν) :
    x ∈ (signedNearCenterPiece S C.center ν (stateSign_sign true)).region := by
  let N := nearCenterClockPiece S C.center ν
  have hband := hxC
  change x ∈ P.region ∧ clockBasePoint P x ∈ C.center.base ∧
    0 < 1 * ((P.coordinate x).2 - C.center.center (clockBasePoint P x)) at hband
  obtain ⟨_, hbase, hpos⟩ := hband
  rw [one_mul] at hpos
  have hstate : (C.positiveCenterPiece.coordinate x).2 =
      (P.coordinate x).2 - C.center.center (clockBasePoint P x) := by
    rw [C.positiveCenterPiece_coordinate]
  have hdisp : |(P.coordinate x).2 - C.center.center (clockBasePoint P x)| < ν := by
    rw [← hstate]
    exact hnear
  have hclockS : clockBasePoint S x = clockBasePoint P x := by
    rw [clockBasePoint_eq, clockBasePoint_eq, hcoord]
  have hN : x ∈ N.region := by
    rw [nearCenterClockPiece_mem]
    refine ⟨hxS, ?_, ?_⟩
    · rw [hclockS]
      exact hbase
    · rw [hcoord, hclockS]
      exact hdisp
  have hclockN : clockBasePoint N = clockBasePoint P := by
    funext y
    rw [clockBasePoint_eq, clockBasePoint_eq]
    rw [show N.coordinate = P.coordinate from hcoord]
  change x ∈ N.region ∧ clockBasePoint N x ∈ C.center.base ∧
    0 < stateSign true * ((N.coordinate x).2 -
      C.center.center (clockBasePoint N x))
  refine ⟨hN, ?_, ?_⟩
  · rw [hclockN]
    exact hbase
  · change 0 < 1 * ((N.coordinate x).2 - C.center.center (clockBasePoint N x))
    rw [hclockN, show N.coordinate = P.coordinate from hcoord, one_mul]
    exact hpos

/-- A positive-center cell point of large prepared scale, with centered
state below both the terminal displacement and the signed-near width, and
with small original lower jets, lies in the terminal piece named by the
large-radius response.
Source: 09-subdivision.tex:454–465,540–571. -/
theorem largeScale_signedNear_mem_terminal_reg
    (C : RegularCriticalBranch P B n θ)
    (F : FullCriticalPreparation C earlier)
    (cell : OpenClockCell F.partition)
    {S T : ScalarIdentityPiece A} {δ η κ ν : ℝ}
    (hcoord : S.coordinate = P.coordinate)
    (hmem : ∀ (x : Space (a + 2)),
      x ∈ (signedNearCenterPiece S C.center ν (stateSign_sign true)).region →
      clockBasePoint (signedNearCenterPiece S C.center ν (stateSign_sign true)) x ∈
        F.partition.cell cell.val →
      δ < C.radius (clockBasePoint P x) →
      |C.center.center (clockBasePoint P x) - (P.coordinate x).2| < η →
      (∀ j : Fin (n + 1), j ≠ 0 →
        ‖iteratedDeriv j.val (B.extension (fun k => x (Fin.castAdd 2 k))
          (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ <
            κ * B.scale (fun k => x (Fin.castAdd 2 k)) (P.coordinate x).1) →
      x ∈ T.region)
    (x : Space (a + 2))
    (hxS : x ∈ S.region)
    (hx : x ∈ preparedClockRegion C.positiveCenterPiece (F.partition.cell cell.val))
    (hscale : F.constant * δ < preparedScaleValue C.positiveCenterPiece
      (F.prepared cell.val) (RegularCriticalBranch.radiusIndex n m) x)
    (hstate : |(C.positiveCenterPiece.coordinate x).2| < min η ν)
    (hjets : ∀ j : Fin (n + 1), j ≠ 0 →
      ‖iteratedDeriv j.val (B.extension (fun k => x (Fin.castAdd 2 k))
        (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ <
          κ * B.scale (fun k => x (Fin.castAdd 2 k)) (P.coordinate x).1) :
    x ∈ T.region := by
  let L := signedNearCenterPiece S C.center ν (stateSign_sign true)
  have hν : |(C.positiveCenterPiece.coordinate x).2| < ν :=
    lt_of_lt_of_le hstate (min_le_right η ν)
  have hη : |(C.positiveCenterPiece.coordinate x).2| < η :=
    lt_of_lt_of_le hstate (min_le_left η ν)
  have hxL : x ∈ L.region :=
    positiveCenter_smallState_mem_signedNear_reg C hcoord hxS hx.1 hν
  have hdisp : |C.center.center (clockBasePoint P x) - (P.coordinate x).2| < η := by
    have hstateEq : (C.positiveCenterPiece.coordinate x).2 =
        (P.coordinate x).2 - C.center.center (clockBasePoint P x) := by
      rw [C.positiveCenterPiece_coordinate]
    rw [abs_sub_comm, ← hstateEq]
    exact hη
  have hclockL : clockBasePoint L x = clockBasePoint P x := by
    rw [signedNearCenterPiece_clockBasePoint, clockBasePoint_eq, clockBasePoint_eq, hcoord]
  have hbase : clockBasePoint L x ∈ F.partition.cell cell.val := by
    rw [hclockL, ← C.positiveCenterPiece_clockBasePoint x]
    exact hx.2
  have hradius := scale_above_constant_radius_gt C F cell hx hscale
  have hradiusP : δ < C.radius (clockBasePoint P x) := by
    rwa [C.positiveCenterPiece_clockBasePoint x] at hradius
  exact hmem x hxL hbase hradiusP hdisp hjets

/-- The intersection of a terminal piece with any chart, taken in the
terminal coordinate, still subdivides into terminal children.
Source: 09-subdivision.tex:384–401,540–583. -/
theorem exists_terminal_on_intersection_reg
    {T Q : ScalarIdentityPiece A} (ε : ℝ) (D : ScalarPieceSubdivision T)
    (hD : ∀ k, RegBox (D.piece k) ε) :
    ∃ E : ScalarPieceSubdivision (intersectScalarPiece T Q),
      ∀ l, terminalScalarPiece_reg (E.piece l) ε :=
  exists_terminal_of_terminal_subdivision_reg ε D hD (intersectScalarPiece T Q)
    (fun _ hx => hx.2)

#print axioms positiveCenter_smallState_mem_signedNear_reg
#print axioms largeScale_signedNear_mem_terminal_reg
#print axioms exists_terminal_on_intersection_reg

end Hilbert16.ScalarSubdivision
