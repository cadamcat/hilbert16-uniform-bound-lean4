import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.PreparedOuterCutoff
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.NearCenterClockPieces
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedOuterDomains
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SmallScaleInnerOuter
/-! # Small positive center states inside the signed near-center clock -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}
    {f : Fin N → Space (a + 1) → ℝ}

/-- A positive-center point whose translated state is below the signed-near
width already lies on that signed-near chart, with the same clock base.
Source: 09-subdivision.tex:403–419,540–571. -/
theorem positiveCenter_small_state_mem_signedNear_clock_reg
    (C : RegularCriticalBranch P B n θ) (η₀ : ℝ) {V : Set (Space (a + 1))}
    {η : ℝ} (hη : η ≤ η₀) {x : Space (a + 2)}
    (hx : x ∈ preparedClockRegion C.positiveCenterPiece V)
    (hpos : 0 < (C.positiveCenterPiece.coordinate x).2)
    (hlt : (C.positiveCenterPiece.coordinate x).2 < η) :
    x ∈ preparedClockRegion
      (signedNearCenterPiece P C.center η₀ (stateSign_sign true)) V := by
  let L := signedNearCenterPiece P C.center η₀ (stateSign_sign true)
  let N := nearCenterClockPiece P C.center η₀
  have hband := hx.1
  change x ∈ P.region ∧ clockBasePoint P x ∈ C.center.base ∧
    0 < (1 : ℝ) * ((P.coordinate x).2 - C.center.center (clockBasePoint P x)) at hband
  have hdiff : (C.positiveCenterPiece.coordinate x).2 =
      (P.coordinate x).2 - C.center.center (clockBasePoint P x) :=
    congrArg Prod.snd (C.positiveCenterPiece_coordinate x)
  have habs : |(P.coordinate x).2 - C.center.center (clockBasePoint P x)| < η₀ := by
    rw [← hdiff, abs_of_pos hpos]
    exact hlt.trans_le hη
  have hnear : x ∈ N.region := by
    rw [nearCenterClockPiece_mem]
    exact ⟨hband.1, hband.2.1, habs⟩
  have hcoordN : N.coordinate = P.coordinate := rfl
  have hbaseN : clockBasePoint N x = clockBasePoint P x :=
    congrFun (clockBasePoint_eq_of_coordinate_eq hcoordN) x
  have hsigned : x ∈ L.region := by
    change x ∈ N.region ∧ clockBasePoint N x ∈ C.center.base ∧
      0 < stateSign true * ((N.coordinate x).2 -
        C.center.center (clockBasePoint N x))
    refine ⟨hnear, ?_, ?_⟩
    · rw [hbaseN]
      exact hband.2.1
    · rw [hcoordN, hbaseN]
      simp only [stateSign, ↓reduceIte, one_mul]
      rw [← hdiff]
      exact hpos
  refine ⟨hsigned, ?_⟩
  rw [positive_signedNear_clockBasePoint_eq_reg C η₀ x]
  exact hx.2

/-- The far small-scale child, cut no wider than the signed-near displacement,
lies in the signed-near prepared clock on the same cell.
Source: 09-subdivision.tex:403–419,540–571. -/
theorem smallScaleOuter_mem_signedNear_clock_reg
    (C : RegularCriticalBranch P B n θ) (η₀ : ℝ)
    {V : Set (Space (a + 1))} (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N)
    {H δ η : ℝ} (hη : η ≤ η₀) {x : Space (a + 2)}
    (hx : x ∈ (smallScaleOuterPiece C.positiveCenterPiece hV hopen Q i
      (H := H) δ η).region) :
    x ∈ preparedClockRegion
      (signedNearCenterPiece P C.center η₀ (stateSign_sign true)) V := by
  have hsmall : x ∈ smallScalePositiveRegion C.positiveCenterPiece Q i δ η := hx.1
  exact positiveCenter_small_state_mem_signedNear_clock_reg C η₀ hη hsmall.1
    hsmall.2.1 hsmall.2.2.1

#print axioms positiveCenter_small_state_mem_signedNear_clock_reg
#print axioms smallScaleOuter_mem_signedNear_clock_reg

end Hilbert16.ScalarSubdivision
