import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.Retest.FormalArray
/-! # Clear points for the analytic-operation window

A lower good contour reads the collar at the entrance of the next band and the whole owning fringe above it.
Below the real ray the first band is read using the other lateral determination at the common root mark.
Source: `02-flags.tex:581–634`; `03-separation.tex:115–130,276–277`; `04-calculus.tex:197–205`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Filter Hilbert16.Blueprint
open Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {O R : PacketRequest m n k b} {T : PacketTest F n b O} {U : PacketTest F n b R}
  {sign : Bool} {j : Fin m} {z : ℂ}

/-- A point at or below the original side and on or above the real ray is clear in the reading band
when its side reaches the original side and its preceding good contour lies beneath the original collar. -/
theorem clearPoint_of_lower_good (below : z ∈ (T.geometry.room sign j).belowSide)
    (upward : 0 ≤ signedHeight sign z) (past : U.workingAnchor - R.backstep < z.re)
    (started : U.geometry.commonStart < z.re)
    (side : (T.geometry.room sign j).side z.re ≤ (U.geometry.room sign j).side z.re)
    (good : ∀ h : 0 < j.val,
      let p : Fin m := ⟨j.val - 1, by omega⟩
      (U.geometry.room sign p).good z.re ≤
        (T.geometry.room sign p).good z.re - (T.geometry.room sign p).collarWidth z.re) :
    ClearPoint U sign j z := by
  have starts (p : Fin m) : (U.geometry.room sign p).start < z.re :=
    (U.geometry.common_start sign p).trans_lt started
  have above (hj : 0 < j.val) : (U.geometry.room sign ⟨j.val - 1, by omega⟩).good z.re < signedHeight sign z := by
    have oldStart : T.geometry.commonStart < z.re :=
      (T.geometry.common_start sign j).symm.trans_lt below.1.1
    have height := below.1.2.1
    rw [T.geometry.entering_boundary sign j hj z.re oldStart] at height
    exact (good hj).trans_lt height
  have lower : (U.geometry.room sign j).lower z.re < signedHeight sign z := by
    by_cases hj : 0 < j.val
    · rw [U.geometry.entering_boundary sign j hj z.re started]
      have collar := (U.geometry.room sign ⟨j.val - 1, by omega⟩).collar_positive z.re (starts _)
      linarith [above hj]
    · have zero : j.val = 0 := by omega
      have ray := (U.geometry.root_ray j zero sign z.re (starts j)).2.1
      have h : (U.geometry.room sign j).lower z.re < 0 := by simpa [signedHeight] using ray
      exact h.trans_le upward
  have sideZ := below.2.trans side
  have order := (U.geometry.room sign j).ordered z.re (starts j)
  have width := (U.geometry.room sign j).side_positive z.re (starts j)
  exact ⟨past, upward, ⟨⟨starts j, lower, by linarith [order.2.2]⟩, sideZ⟩, above⟩

/-- On the original fringe a lower good contour makes a clear point strictly above the reading's own good
contour, so the reading also supplies the seam estimate. -/
theorem fringe_clearPoint_of_lower_good (fringe : z ∈ (T.geometry.room sign j).fringe)
    (upward : 0 ≤ signedHeight sign z) (past : U.workingAnchor - R.backstep < z.re)
    (started : U.geometry.commonStart < z.re)
    (side : (T.geometry.room sign j).side z.re ≤ (U.geometry.room sign j).side z.re)
    (good : ∀ p, (U.geometry.room sign p).good z.re ≤
      (T.geometry.room sign p).good z.re - (T.geometry.room sign p).collarWidth z.re) :
    ClearPoint U sign j z ∧ (U.geometry.room sign j).good z.re < signedHeight sign z :=
  ⟨clearPoint_of_lower_good (BandRoom.fringe_subset_belowSide _ fringe) upward past started side (fun _ => good _),
    (good j).trans_lt fringe.2.1⟩

/-- The first band below the ray lies in the band of the other sign. -/
theorem belowSide_other_sign (first : j.val = 0) (inside : z ∈ (T.geometry.room sign j).domain)
    (low : signedHeight sign z ≤ 0) : z ∈ (T.geometry.room (!sign) j).belowSide := by
  have height : signedHeight (!sign) z = -signedHeight sign z := by
    cases sign <;> simp [signedHeight, lateralSign]
  have upward : 0 ≤ signedHeight (!sign) z := by rw [height]; exact neg_nonneg.mpr low
  have common := (T.geometry.common_start sign j).symm.trans_lt inside.1
  let room := T.geometry.room (!sign) j
  have began : room.start < z.re := (T.geometry.common_start (!sign) j).trans_lt common
  have firstLow : room.lower z.re < 0 := by
    have ray := (T.geometry.root_ray j first (!sign) z.re began).2.1
    simpa [signedHeight] using ray
  have good : signedHeight (!sign) z < room.good z.re := by
    have limit := T.geometry.first_lower j first sign z.re common
    have lower := inside.2.1
    rw [height]
    change -(T.geometry.room sign j).lower z.re ≤ room.good z.re at limit
    linarith
  have order := room.ordered z.re began
  have collar := room.collar_positive z.re began
  have buffer := room.side_positive z.re began
  exact ⟨⟨began, firstLow.trans_le upward, by linarith [order.2.1, order.2.2]⟩, by linarith [order.2.1]⟩

/-- A point below the ray in the first band is clear for the other sign if the reading's other side
contains the original other side. -/
theorem clearPoint_other_sign (first : j.val = 0) (inside : z ∈ (T.geometry.room sign j).domain)
    (low : signedHeight sign z ≤ 0) (past : U.workingAnchor - R.backstep < z.re)
    (started : U.geometry.commonStart < z.re)
    (side : (T.geometry.room (!sign) j).side z.re ≤ (U.geometry.room (!sign) j).side z.re) :
    ClearPoint U (!sign) j z := by
  have height : signedHeight (!sign) z = -signedHeight sign z := by
    cases sign <;> simp [signedHeight, lateralSign]
  exact clearPoint_of_lower_good (belowSide_other_sign first inside low)
    (by rw [height]; exact neg_nonneg.mpr low) past started side (fun h => (ne_of_gt h first).elim)

variable {Tag : Type} {K : PacketCore Tag F n b}

/-- When the original path starts at the cut, a family on the same path cannot move the cut earlier to pay a lead. -/
theorem lead_after_same_path_start (same : U.path = T.path) (atCut : T.path.start = T.workingAnchor - O.backstep)
    {lead : ℝ} (past : U.workingAnchor - R.backstep + lead < z.re) :
    T.workingAnchor - O.backstep + lead < z.re := by
  have room := U.path_backstep
  rw [same, atCut] at room
  exact (add_le_add room (le_rfl : lead ≤ lead)).trans_lt past

private theorem rawSignGerm {α : PacketLabel m} (first : α.1 = 0) {tag : Tag} {x : ComplexSpace (n + k)}
    (r : RepresentativeAt (K.raw (!sign) α) tag x) (r' : RepresentativeAt (K.raw sign α) tag x) :
    (K.raw (!sign) α).value r.representative =ᶠ[𝓝 x] (K.raw sign α).value r'.representative := by
  have root : α = PacketLabel.root m := by
    obtain ⟨depth, coordinates⟩ := α
    obtain rfl : depth = 0 := first
    exact congrArg _ (funext fun i => i.elim0)
  subst α
  obtain ⟨central⟩ := K.root_coverage (!sign) r.representative x r.contains
  have centralLift := central.same_lift.trans r.same_lift
  filter_upwards [((K.raw (!sign) (PacketLabel.root m)).domain_open r.representative).mem_nhds r.contains,
    ((K.raw sign (PacketLabel.root m)).domain_open r'.representative).mem_nhds r'.contains,
    (K.central.domain_open central.representative).mem_nhds central.contains] with y left right mid
  exact (K.root_identity (!sign) tag y ⟨r.representative, left, r.same_lift⟩
    ⟨central.representative, mid, centralLift⟩).trans
    (K.root_identity sign tag y ⟨r'.representative, right, r'.same_lift⟩
      ⟨central.representative, mid, centralLift⟩).symm

/-- First-band estimates transfer between representatives of the two lateral raws at the same mark. -/
theorem firstBandRead_of_otherSign {M weight ε : ℝ} {logs : Fin k → ℝ} {tag : Tag} {x : ComplexSpace (n + k)}
    (first : j.val = 0) (r : RepresentativeAt (K.raw (!sign) ⟨j.castSucc, 0⟩) tag x)
    (r' : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) tag x)
    (read : BandRead K R M weight ε logs r) : BandRead K R M weight ε logs r' := by
  have germ := rawSignGerm (α := ⟨j.castSucc, 0⟩) (Fin.ext first) r r'
  have jets (word : List (ComplexDerivativeSlot (n + k))) := (complexIndependentJet_eventuallyEq germ word).eq_of_nhds
  refine ⟨fun word mem ordinary => ?_, fun word mem ordinary => ?_, fun word mem l earliest later => ?_⟩
  · rw [← jets word]
    exact read.ordinary word mem ordinary
  · rw [← jets word]
    exact read.close word mem ordinary
  · rw [← jets word]
    exact read.free word mem l earliest later

/-- Read the original usable band from a family with lower good contours and sides that reach the original sides.
The angular read at the opposite sign covers points below the first ray, where there is no owning fringe to read. -/
theorem windowRead_of_lower_contours {Q : PacketRequest m n k b} (E : PacketEvaluation K T)
    (mark : Bool → Fin m → Tag) {M weight ε : ℝ} {logs : Fin k → ℝ}
    (below : z ∈ (T.geometry.room sign j).belowSide)
    (domain : z ∈ E.domain sign ⟨j.castSucc, 0⟩ ∨ z ∈ (T.geometry.room sign j).fringe)
    (started : U.geometry.commonStart < z.re)
    (side : ∀ σ, (T.geometry.room σ j).side z.re ≤ (U.geometry.room σ j).side z.re)
    (good : ∀ p, (U.geometry.room sign p).good z.re ≤
      (T.geometry.room sign p).good z.re - (T.geometry.room sign p).collarWidth z.re)
    (rootMark : j.val = 0 → mark (!sign) j = mark sign j)
    (germ : SameGermAt (K.raw sign ⟨j.castSucc, 0⟩) (E.lift sign j) (mark sign j) (T.input z))
    (read : ∀ σ, ClearPoint U σ j z →
      ∃ r : RepresentativeAt (K.raw σ ⟨j.castSucc, 0⟩) (mark σ j) (T.input z),
        BandRead K Q M weight ε logs r ∧
          ((U.geometry.room σ j).good z.re < signedHeight σ z → BandSeam K Q ε mark r)) :
    ∃ r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) (mark sign j) (T.input z),
      BandRead K Q M weight ε logs r ∧ (z ∈ (T.geometry.room sign j).fringe → BandSeam K Q ε mark r) := by
  have past : U.workingAnchor - R.backstep < z.re := U.geometry_backstep ▸ started
  rcases le_or_gt 0 (signedHeight sign z) with up | down
  · have clear := clearPoint_of_lower_good below up past started (side sign) (fun _ => good _)
    obtain ⟨rep, band, seam⟩ := read sign clear
    exact ⟨rep, band, fun fringe => seam ((good j).trans_lt fringe.2.1)⟩
  · have outerStart := (T.geometry.common_start sign j).symm.trans_lt below.1.1
    have first : j.val = 0 := by
      by_contra notFirst
      have later := Nat.pos_of_ne_zero notFirst
      let p : Fin m := ⟨j.val - 1, by omega⟩
      have collar := (T.geometry.room sign p).collar_small z.re
        ((T.geometry.common_start sign p).trans_lt outerStart)
      have low := below.1.2.1
      rw [T.geometry.entering_boundary sign j later z.re outerStart] at low
      change (T.geometry.room sign p).good z.re - (T.geometry.room sign p).collarWidth z.re <
        signedHeight sign z at low
      linarith [collar.1, collar.2]
    have noFringe (fringe : z ∈ (T.geometry.room sign j).fringe) : False := by
      have collar := (T.geometry.room sign j).collar_small z.re below.1.1
      linarith [collar.1, collar.2, fringe.2.1]
    have inside := domain.resolve_right noFringe
    obtain ⟨actual, _⟩ := (E.raw sign ⟨j.castSucc, 0⟩).representative_at inside (E.raw_lift sign j 0) rfl
    obtain ⟨rep, _⟩ := germ actual
    have opposite : ∃ r : RepresentativeAt (K.raw (!sign) ⟨j.castSucc, 0⟩) (mark sign j) (T.input z),
        BandRead K Q M weight ε logs r := by
      rw [← rootMark first]
      obtain ⟨r, band, _⟩ := read (!sign) (clearPoint_other_sign first below.1 down.le past started (side (!sign)))
      exact ⟨r, band⟩
    obtain ⟨r, band⟩ := opposite
    exact ⟨rep, firstBandRead_of_otherSign first r rep band, fun fringe => (noFringe fringe).elim⟩

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.clearPoint_of_lower_good
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.fringe_clearPoint_of_lower_good
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.belowSide_other_sign
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.clearPoint_other_sign
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.lead_after_same_path_start
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.firstBandRead_of_otherSign
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.windowRead_of_lower_contours
