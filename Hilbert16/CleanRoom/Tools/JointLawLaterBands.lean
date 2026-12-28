import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawActualOrdinaryTaylor
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawEarlierBandInduction
import Hilbert16.CleanRoom.Tools.JointLawEarlierSideComparisonThreshold
import Hilbert16.CleanRoom.Tools.JointLawFinalSideIntervalClearance
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawLowerEdgeAtNewJoin
import Hilbert16.CleanRoom.Tools.JointLawLowerPowerOnMatchedFlags
import Hilbert16.CleanRoom.Tools.JointLawLoweredSideAtBoundedAnchors
import Hilbert16.CleanRoom.Tools.JointLawPaidCommonJoinSupports
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideInwardBuffer
import Hilbert16.CleanRoom.Tools.JointLawRetainedBandBoundaries
import Hilbert16.CleanRoom.Tools.JointLawRetainedBandFamily
import Hilbert16.CleanRoom.Tools.JointLawRetainedFlagValues
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawSideBarrierOnMatchedFlags
import Hilbert16.CleanRoom.Tools.JointLawSideClearanceAtEarlierSide
import Hilbert16.CleanRoom.Tools.JointLawUniformNativeRoomDrift
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
import Hilbert16.RequestRooms.AngularRooms
/-! # Later tests of the context inside the earlier bands of a scalar

A later family of the context on the paths of an earlier family of another scalar of the frame has bands inside
the earlier bands, after its sides are moved inward and one common delay. At the retained joins the good contours
are the earlier ones. At every other join the later angle is at most half the earlier one.
Source: `02-flags.tex:581–630,659–697`; `03-separation.tex:43–54,91–112,142–147,191–205`;
`04-calculus.tex:34–77,95–109`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Hilbert16.FlagContours Hilbert16.CleanRoom.Calculation
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
open Hilbert16.InversePackets.DatumEstimates
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}

/-- Tests of the context which continue the tests of a scalar of its frame: the same paths and marks, starts within
one common delay, and the angles and good contours of the retained joins.
Source: `03-separation.tex:91–112,142–147,191–205`; `04-calculus.tex:34–77,95–109`. -/
structure LaterTests (joins : Finset (Fin m)) (old : ControlledPacketTests F b R ι)
    (mark : ∀ i, PacketFlagEvaluation Out (old.test i)) (A : ControlledPacketTests F b W ι)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)) (delay : ℝ) : Prop where
  path : ∀ i, SamePacketPath (old.test i) (A.test i)
  starts : ∀ i, (old.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart
  anchors : ∀ i, (A.test i).workingAnchor ≤ (old.test i).workingAnchor + delay
  lifts : ∀ i, (seed i).lift = (mark i).lift
  angles : ∀ i j, j ∈ joins → (A.test i).geometry.epsilon j = (old.test i).geometry.epsilon j
  contours : ∀ i sign j, j ∈ joins → ∀ u, (A.test i).geometry.commonStart < u →
    ((A.test i).geometry.room sign j).good u = ((old.test i).geometry.room sign j).good u

variable {joins : Finset (Fin m)} {old : ControlledPacketTests F b R ι}
  {mark : ∀ i, PacketFlagEvaluation Out (old.test i)} {A : ControlledPacketTests F b W ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {delay : ℝ}

theorem LaterTests.rate (L : LaterTests joins old mark A seed delay) (i : ι) :
    (A.test i).path.rate = (old.test i).path.rate := by
  unfold FreePath.rate
  rw [(L.path i).2.1]

theorem LaterTests.input (L : LaterTests joins old mark A seed delay) (i : ι) (z : ℂ) :
    (old.test i).input z = (A.test i).input z := by
  dsimp [PacketTest.input]
  rw [(L.path i).1, (L.path i).2.2.2.2.2]

/-- The determinations agree where both rooms contain the point.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:90–109,141–158`. -/
theorem LaterTests.logarithm (same : SameFrame C Out) (L : LaterTests joins old mark A seed delay) (i : ι)
    (sign : Bool) (j l : Fin m) {z : ℂ} (new : z ∈ ((A.test i).geometry.room sign j).domain)
    (earlier : z ∈ ((old.test i).geometry.room sign j).domain) :
    ((A.test i).geometry.determination sign j).logarithm l z =
      ((old.test i).geometry.determination sign j).logarithm l z :=
  PacketFlagEvaluation.logarithmValue_eq_of_matched (seed i) (mark i) sign j l new earlier
    (congrFun (congrFun (congrFun same.logarithm.symm sign) j) l) (congrFun (congrFun (L.lifts i) sign) j)
    (L.input i z).symm

set_option maxHeartbeats 1500000 in
/-- The lower boundary of a band after a join with the earlier contour and a smaller collar, or with a halved
angle, lies above the earlier one. Source: `02-flags.tex:581–630,672–690`; `03-separation.tex:142–147,191–205`. -/
theorem LaterTests.entering (same : SameFrame C Out) (L : LaterTests joins old mark A seed delay)
    (i : ι) (sign : Bool) (j : Fin m) (u : ℝ) (positive : 0 < j.val)
    (past : (A.test i).geometry.commonStart < u)
    (width : ∀ l, l ∈ joins →
      ((A.test i).geometry.room sign l).collarWidth u ≤ ((old.test i).geometry.room sign l).collarWidth u)
    (smaller : ∀ l, l ∉ joins → 2 * (A.test i).geometry.epsilon l ≤ (old.test i).geometry.epsilon l)
    (covered : let prev : Fin m := ⟨j.val - 1, by omega⟩
      atHeight sign u (((A.test i).geometry.room sign prev).good u) ∈ ((old.test i).geometry.room sign prev).domain)
    (error : (old.test i).geometry.error.value u ≤ 1 / 25) :
    ((old.test i).geometry.room sign j).lower u ≤ ((A.test i).geometry.room sign j).lower u := by
  let prev : Fin m := ⟨j.val - 1, by omega⟩
  let U := A.test i
  let T := old.test i
  have earlier : T.geometry.commonStart < u := (L.starts i).trans_lt past
  by_cases held : prev ∈ joins
  · exact U.geometry.lower_le_of_previous_collar T.geometry sign j positive u past earlier
      (L.contours i sign prev held u past) (width prev held)
  · have rates (l : Fin m) (t : ℝ) : U.path.rate l t = T.path.rate l t := congrFun (congrFun (L.rate i) l) t
    let z := atHeight sign u ((U.geometry.room sign prev).good u)
    have startNew : (U.geometry.room sign prev).start < z.re := by
      rw [U.geometry.common_start, atHeight_re]
      exact past
    have margin : |signedHeight sign z - (U.geometry.room sign prev).good z.re| <
        (U.geometry.room sign prev).collarWidth z.re := by
      change |signedHeight sign (atHeight sign u _) - (U.geometry.room sign prev).good (atHeight sign u _).re| < _
      rw [atHeight_re, signedHeight_atHeight, sub_self, abs_zero]
      exact (U.geometry.room sign prev).collar_positive _ (by simpa only [z, atHeight_re] using startNew)
    have goodNew := (BandRoom.mem_collar_of_past_of_margin (U.geometry.room sign prev) startNew margin).1
    have goodOld : z ∈ (T.geometry.room sign prev).domain := covered
    exact T.geometry.lower_le_of_halved_previous_angle U.geometry rates sign j positive u past earlier
      error (smaller prev held) goodOld (congrArg Complex.im (L.logarithm same i sign prev prev goodNew goodOld))

set_option maxHeartbeats 1500000 in
/-- A larger side weight and a smaller side power move every side inward. The final side uses the vertical decrease
of its scale on half the earlier side interval.
Source: `02-flags.tex:581–630,659–697`; `03-separation.tex:43–54,142–147,191–205`. -/
theorem LaterTests.sides (same : SameFrame C Out) (L : LaterTests joins old mark A seed delay)
    (i : ι) (sign : Bool) (u : ℝ) (past : (A.test i).geometry.commonStart < u)
    (sideMargin : (old.test i).geometry.sideWeight + 1 ≤ (A.test i).geometry.sideWeight) :
    let T := old.test i
    let U := A.test i
    U.geometry.sidePower ≤ T.geometry.sidePower →
    T.geometry.error.value u ≤ 1 / 100 → T.geometry.error.value u + U.geometry.error.value u ≤ 2 →
    (∀ j, Real.exp 6 + 11 ≤ T.path.referenceLog j u) →
    (∀ j, T.geometry.epsilon j / T.path.rate j u ≤ 1 / 2) →
    (∀ j l z, j ≤ l → z ∈ (T.geometry.room sign j).domain → z.re = u →
      2 ≤ ((T.geometry.determination sign j).scale l z).re) →
    (∀ j, 2 * (U.geometry.room sign j).sideWidth u ≤ (T.geometry.room sign j).sideWidth u) →
    (∀ j, 2 ≤ (Real.exp (T.path.referenceLog j u - 1) * T.path.rate j u / 8) * ((T.geometry.room sign j).sideWidth u / 2)) →
    ∀ j : Fin m, (U.geometry.room sign j).lower u < (T.geometry.room sign j).side u →
      (U.geometry.room sign j).side u + (U.geometry.room sign j).sideWidth u < (T.geometry.room sign j).upper u ∧
      (j.val + 1 < m → (U.geometry.room sign j).side u ≤ (T.geometry.room sign j).side u) := by
  intro T U power small error large cosine scales widths paid j edge
  have earlier : (T.geometry.room sign j).start < u :=
    ((T.geometry.common_start sign j).trans_le (L.starts i)).trans_lt past
  have later : (U.geometry.room sign j).start < u := (U.geometry.common_start sign j).trans_lt past
  have comparison (y : ℝ) (above : (T.geometry.room sign j).side u ≤ y)
      (inOld : atHeight sign u y ∈ (T.geometry.room sign j).domain)
      (inNew : atHeight sign u y ∈ (U.geometry.room sign j).domain) :
      let z := atHeight sign u y
      ((U.geometry.determination sign j).barrier j U.geometry.sideWeight U.geometry.sidePower z).re ≤
        ((T.geometry.determination sign j).barrier j T.geometry.sideWeight T.geometry.sidePower z).re -
          (U.geometry.sideWeight - T.geometry.sideWeight) *
            (∑ l ∈ Finset.univ.filter (j < ·), ((T.geometry.determination sign j).scale l z).re) := by
    let z := atHeight sign u y
    have logs (l : Fin m) := L.logarithm same i sign j l inNew inOld
    have sideNonneg : 0 ≤ (T.geometry.room sign j).side u := by
      let B := T.geometry.room sign j
      linarith [(B.collar_small u earlier).1, (B.ordered u earlier).2.1,
        B.collar_positive u earlier, B.side_positive u earlier]
    have lower : -(1 / T.path.rate j u) ≤ y :=
      (neg_nonpos.mpr (one_div_pos.mpr (T.geometry.rates_positive sign j u earlier)).le).trans (sideNonneg.trans above)
    have phase := inwardSide_abs_phase T.geometry inOld small lower
    have real := (abs_le.mp (T.geometry.angular_real sign j j z le_rfl inOld)).1
    rw [show z.re = u from atHeight_re sign u y] at real
    exact matchedBarrier_re_le_of_lowerPower T.geometry U.geometry sign j z inOld power logs
      (by linarith only [real, large j, small, Real.exp_pos 6]) (by linarith only [real, large j, small]) phase
  by_cases next : j.val + 1 < m
  · have side := T.geometry.side_le_of_earlier_barrier U.geometry sign j u earlier later edge (by
      intro z inNew
      have inOld := ec_side_height_mem_band (T.geometry.room sign j) earlier
      let l : Fin m := ⟨j.val + 1, next⟩
      have jl : j < l := Nat.lt_succ_self _
      have atSide (r : Fin m) (hr : j ≤ r) : 2 ≤ ((T.geometry.determination sign j).scale r z).re :=
        scales j r z hr inOld (atHeight_re sign u _)
      have sumLarge : 2 ≤ ∑ r ∈ Finset.univ.filter (j < ·), ((T.geometry.determination sign j).scale r z).re :=
        (atSide l jl.le).trans (Finset.single_le_sum
          (f := fun r => ((T.geometry.determination sign j).scale r z).re)
          (fun r hr => (by norm_num : (0 : ℝ) ≤ 2).trans (atSide r (Finset.mem_filter.mp hr).2.le))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, jl⟩))
      have raise : 1 ≤ U.geometry.sideWeight - T.geometry.sideWeight :=
        le_sub_iff_add_le.mpr (by simpa only [add_comm] using sideMargin)
      have cost := mul_le_mul raise sumLarge (by norm_num) (le_trans zero_le_one raise)
      exact T.geometry.sideBarrier_nonpos_of_comparison U.geometry sign j u earlier inNew
        (comparison _ le_rfl inOld inNew) (error.trans (by simpa only [one_mul] using cost)))
    have width := widths j
    have positive := (U.geometry.room sign j).side_positive u later
    exact ⟨by linarith only [side, width, positive, ((T.geometry.room sign j).ordered u earlier).2.2], fun _ => side⟩
  · have final : j.val + 1 = m := by have := j.isLt; omega
    have empty : Finset.univ.filter (j < ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro l hl
      have next := (Finset.mem_filter.mp hl).2
      exact (by have := l.isLt; omega : ¬ j.val < l.val) next
    refine ⟨finalSideInterval_below_earlier_upper_of_comparison T.geometry U.geometry sign j final u earlier later
      edge (widths j) ?_ small error (by linarith [large j, Real.exp_pos 6]) (cosine j) (paid j), fun h => (next h).elim⟩
    intro y above inOld inNew
    simpa only [empty, Finset.sum_empty, mul_zero, sub_zero] using comparison y above inOld inNew

/-- Read the later tests after a restriction of their starts by one common delay.
Source: `03-separation.tex:91–112,142–147,191–205,1335–1392`; `04-calculus.tex:34–77`. -/
theorem LaterTests.cut (L : LaterTests joins old mark A seed delay) (angular : A.InAngularRooms) (d : ℝ) (positive : 0 ≤ d) :
    ∃ (B : ControlledPacketTests F b W ι) (seed' : ∀ i, PacketFlagEvaluation C (B.test i)),
      LaterTests joins old mark B seed' (delay + d) ∧ B.InAngularRooms ∧ RoomComparisonReadback A B ∧
      ∀ i, SamePacketPath (A.test i) (B.test i) ∧ (seed' i).lift = (seed i).lift ∧
        PacketTestStartRestriction (A.test i) (B.test i) ((A.test i).geometry.commonStart + d) ((A.test i).workingAnchor + d) := by
  let a (i : ι) := (A.test i).workingAnchor + d
  have taylor : Nonempty (OrdinaryTaylorControl A 0) :=
    ordinaryTaylorAt_of_derivativeTaylor A (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨cut, flags, rooms, _, readback, same⟩ :=
    contextTests_reanchor_at_order A angular seed taylor a (fun i => le_add_of_nonneg_right positive)
  have atCut (i : ι) : a i - W.backstep = (A.test i).geometry.commonStart + d := by
    dsimp [a]
    rw [(A.test i).geometry_backstep]
    ring
  have restricted (i : ι) : PacketTestStartRestriction (A.test i) (cut.family.test i)
      ((A.test i).geometry.commonStart + d) ((A.test i).workingAnchor + d) := atCut i ▸ cut.tests i
  have startLater (i : ι) : (A.test i).geometry.commonStart ≤ (cut.family.test i).geometry.commonStart :=
    (le_add_of_nonneg_right positive).trans_eq (restricted i).start.symm
  refine ⟨cut.family, flags, ⟨fun i => concatenatePath (L.path i) (same i).2, fun i => (L.starts i).trans (startLater i),
    fun i => ?_, fun i => (same i).1.trans (L.lifts i),
    fun i j held => (congrFun (restricted i).epsilon j).trans (L.angles i j held), fun i sign j held u past => ?_⟩,
    rooms, readback, fun i => ⟨(same i).2, (same i).1, restricted i⟩⟩
  · rw [(restricted i).anchor, ← add_assoc]
    linarith only [L.anchors i]
  · exact (congrFun ((restricted i).rooms sign j).2.1 u).trans (L.contours i sign j held u ((startLater i).trans_lt past))

set_option maxHeartbeats 3000000 in
/-- After one more common delay the later bands lie inside the earlier ones.
Source: `02-flags.tex:581–630,659–697`; `03-separation.tex:43–54,91–112,142–147,191–205`;
`04-calculus.tex:34–77`. -/
theorem LaterTests.exists_cut_inside {old : ControlledPacketTests F b R ℕ}
    {mark : ∀ i, PacketFlagEvaluation Out (old.test i)} {A : ControlledPacketTests F b W ℕ}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (same : SameFrame C Out)
    (L : LaterTests joins old mark A seed delay) (angular : A.InAngularRooms) (forward : old.UniformClockFreeThresholds)
    (sideMargin : ∀ i, (old.test i).geometry.sideWeight + 1 ≤ (A.test i).geometry.sideWeight)
    (power : ∀ i, (A.test i).geometry.sidePower ≤ (old.test i).geometry.sidePower)
    (width : ∀ i sign j u, (A.test i).geometry.commonStart < u →
      2 * ((A.test i).geometry.room sign j).sideWidth u ≤ ((old.test i).geometry.room sign j).sideWidth u)
    (collar : ∀ i sign j, j ∈ joins → ∀ u, (A.test i).geometry.commonStart < u →
      ((A.test i).geometry.room sign j).collarWidth u ≤ ((old.test i).geometry.room sign j).collarWidth u)
    (smaller : ∀ i j, j ∉ joins → 2 * (A.test i).geometry.epsilon j ≤ (old.test i).geometry.epsilon j) :
    ∃ (B : ControlledPacketTests F b W ℕ) (seed' : ∀ i, PacketFlagEvaluation C (B.test i)) (delay' : ℝ),
      LaterTests joins old mark B seed' delay' ∧ B.InAngularRooms ∧ RoomComparisonReadback A B ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((old.test i).geometry.room sign j).domain) ∧
      (∀ i, SamePacketPath (A.test i) (B.test i) ∧ (A.test i).workingAnchor ≤ (B.test i).workingAnchor ∧
        (seed' i).lift = (seed i).lift ∧ (B.test i).geometry.epsilon = (A.test i).geometry.epsilon ∧
        ∀ sign j, ((B.test i).geometry.room sign j).good = ((A.test i).geometry.room sign j).good) ∧
      ∀ i, (B.test i).geometry.sidePower = (A.test i).geometry.sidePower ∧ (B.test i).path = (A.test i).path ∧
        (B.test i).ordinary = (A.test i).ordinary := by
  obtain ⟨H, numerical, comparisons⟩ := earlierSideComparison_threshold old
  have clockFree : H.ClockFree := fun e used => (numerical e used).clockFree
  have names (e : RateExpression m × ℝ) (used : e ∈ H.comparisons) := (numerical e used).mem_threshold old
  obtain ⟨wait, waitPositive, ready⟩ :=
    ControlledPacketTests.UniformClockFreeThresholds.exists_common_delay forward H clockFree names
  obtain ⟨uOld, smallOld⟩ := eventually_atTop.mp
    (old.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
  obtain ⟨uNew, smallNew⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  let d := max wait (max uOld uNew + old.anchorFloor + R.backstep)
  have dPositive : 0 ≤ d := waitPositive.trans (le_max_left _ _)
  obtain ⟨B, flags, LB, rooms, readB, cuts⟩ := L.cut angular d dPositive
  have bounds (i : ℕ) (sign : Bool) (u : ℝ) (past : (B.test i).geometry.commonStart < u) :
      let T := old.test i
      let U := B.test i
      ∀ j : Fin m,
        (0 < j.val → (T.geometry.room sign j).lower u ≤ (U.geometry.room sign j).lower u) ∧
        (U.geometry.room sign j).lower u < (T.geometry.room sign j).side u ∧
        atHeight sign u ((U.geometry.room sign j).good u) ∈ (T.geometry.room sign j).domain ∧
        (U.geometry.room sign j).side u + (U.geometry.room sign j).sideWidth u < (T.geometry.room sign j).upper u := by
    dsimp only
    let T := old.test i
    let U := B.test i
    have cutI := (cuts i).2.2
    have oldPast : T.geometry.commonStart < u := (LB.starts i).trans_lt past
    have alignedPast : (A.test i).geometry.commonStart < u :=
      ((le_add_of_nonneg_right dPositive).trans_eq cutI.start.symm).trans_lt past
    have after : T.geometry.commonStart + d ≤ u := by
      have h : T.geometry.commonStart + d ≤ (A.test i).geometry.commonStart + d := by linarith only [L.starts i]
      exact (h.trans_eq cutI.start.symm).trans past.le
    have numericalReady : H.Ready T.path u := by
      apply ready i u
      change T.workingAnchor - R.backstep + wait ≤ u
      rw [← T.geometry_backstep]
      linarith only [after, le_max_left wait (max uOld uNew + old.anchorFloor + R.backstep)]
    have afterFloor : max uOld uNew ≤ u := by
      have anchor := (old.anchor_floor i).trans T.working_anchor_after_tuning
      rw [T.geometry_backstep] at after
      dsimp [d] at after
      linarith only [anchor, after, le_max_right wait (max uOld uNew + old.anchorFloor + R.backstep)]
    have oldErr : T.geometry.error.value u ≤ 1 / 100 :=
      (old.geometry_error_bound i u (T.geometry_backstep ▸ oldPast.le)).trans
        (smallOld u ((le_max_left _ _).trans afterFloor)).le
    have newErr : U.geometry.error.value u ≤ 1 := by
      rw [cutI.error]
      exact (A.geometry_error_bound i u ((A.test i).geometry_backstep ▸ alignedPast.le)).trans
        (smallNew u ((le_max_right _ _).trans afterFloor)).le
    have p : U.geometry.sidePower ≤ T.geometry.sidePower := cutI.sidePower.trans_le (power i)
    have margin : T.geometry.sideWeight + 1 ≤ U.geometry.sideWeight := (sideMargin i).trans_eq cutI.sideWeight.symm
    have sideWidths j : 2 * (U.geometry.room sign j).sideWidth u ≤ (T.geometry.room sign j).sideWidth u := by
      rw [congrFun (cutI.rooms sign j).2.2.2.2.2 u]
      exact width i sign j u alignedPast
    have collarWidths (j : Fin m) (held : j ∈ joins) :
        (U.geometry.room sign j).collarWidth u ≤ (T.geometry.room sign j).collarWidth u := by
      rw [congrFun (cutI.rooms sign j).2.2.2.2.1 u]
      exact collar i sign j held u alignedPast
    have smallerAngles (j : Fin m) (unheld : j ∉ joins) : 2 * U.geometry.epsilon j ≤ T.geometry.epsilon j := by
      rw [cutI.epsilon]
      exact smaller i j unheld
    obtain ⟨log, cosine, scales, paid⟩ := comparisons i sign u oldPast numericalReady
    exact earlierBand_boundaries_from_sideComparisons T.geometry U.geometry sign u oldPast past
      (fun j positive covered => LB.entering same i sign j u positive past collarWidths smallerAngles
        covered (oldErr.trans (by norm_num)))
      (LB.sides same i sign u past margin p oldErr (by linarith only [oldErr, newErr]) log cosine scales sideWidths paid)
  obtain ⟨E, final, angularE, readE, inside, kept, _, powers⟩ := contextTests_insideOlderBands old B rooms flags LB.starts
    (fun i sign j u positive past => (bounds i sign u past j).1 positive)
    (fun i sign j u past => (bounds i sign u past j).2.2.2)
  refine ⟨E, final, delay + d, ⟨fun i => concatenatePath (LB.path i) (kept i).1,
    fun i => (LB.starts i).trans_eq (kept i).2.2.1.symm, fun i => (kept i).2.1.trans_le (LB.anchors i),
    fun i => (kept i).2.2.2.1.trans (LB.lifts i),
    fun i j held => (congrFun (kept i).2.2.2.2.1 j).trans (LB.angles i j held),
    fun i sign j held u past => (congrFun ((kept i).2.2.2.2.2 sign j) u).trans
      (LB.contours i sign j held u ((kept i).2.2.1 ▸ past))⟩, angularE, readB.trans readE, inside, fun i => ?_,
    fun i => ⟨(powers i).1.trans (cuts i).2.2.sidePower, (powers i).2.1.trans (cuts i).2.2.path,
      (powers i).2.2.trans (cuts i).2.2.ordinary⟩⟩
  have cutI := (cuts i).2.2
  exact ⟨concatenatePath (cuts i).1 (kept i).1,
    ((le_add_of_nonneg_right dPositive).trans_eq cutI.anchor.symm).trans_eq (kept i).2.1.symm,
    (kept i).2.2.2.1.trans (cuts i).2.1, (kept i).2.2.2.2.1.trans cutI.epsilon,
    fun sign j => ((kept i).2.2.2.2.2 sign j).trans (cutI.rooms sign j).2.1⟩

variable {plan : ∀ Q, PlannedPacketRequest C Q} {V : PacketAvailability C plan} {rate : ℝ}

set_option maxHeartbeats 3000000 in
/-- A later family of the context gives tests inside the bands of an earlier family of a scalar of the frame. Its
sides are moved inward beyond the earlier ones, its collars are made thinner, and its starts are delayed.
Source: `02-flags.tex:581–630,659–697`; `03-separation.tex:43–54,91–112,142–147,191–205,1211–1287`;
`04-calculus.tex:34–77,95–109`. -/
theorem laterTests_inside_earlier (same : SameFrame C Out) (old : ControlledPacketTests F b R ℕ)
    (mark : ∀ i, PacketFlagEvaluation Out (old.test i)) (forward : old.UniformClockFreeThresholds)
    {side : ℝ} (sides : ∀ i, (old.test i).geometry.sideWeight ≤ side)
    (native : SelectedHistoryFamily V rate W) (delay : ℝ)
    (bounded : ∀ i, (native.family.test i).workingAnchor ≤ (old.test i).workingAnchor + delay)
    (path : ∀ i, SamePacketPath (old.test i) (native.family.test i))
    (lifts : ∀ i, (native.evaluation i).lift = (mark i).lift)
    (angles : ∀ i j, j ∈ joins → (native.family.test i).geometry.epsilon j = (old.test i).geometry.epsilon j)
    (contours : ∀ i sign j, j ∈ joins → ∀ u,
      (native.family.test i).geometry.commonStart < u → (old.test i).geometry.commonStart < u →
      ((native.family.test i).geometry.room sign j).good u = ((old.test i).geometry.room sign j).good u)
    (smaller : ∀ i j, j ∉ joins → 2 * (native.family.test i).geometry.epsilon j ≤ (old.test i).geometry.epsilon j) :
    ∃ (B : ControlledPacketTests F b W ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)) (delay' : ℝ),
      LaterTests joins old mark B seed delay' ∧ B.InAngularRooms ∧ RoomComparisonReadback native.family B ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((old.test i).geometry.room sign j).domain) ∧
      ∀ i, SamePacketPath (native.family.test i) (B.test i) ∧
        (native.family.test i).workingAnchor ≤ (B.test i).workingAnchor ∧
        (seed i).lift = (native.evaluation i).lift ∧
        (B.test i).geometry.epsilon = (native.family.test i).geometry.epsilon ∧
        ∀ sign j u, (B.test i).geometry.commonStart < u →
          ((B.test i).geometry.room sign j).good u = ((native.family.test i).geometry.room sign j).good u := by
  let w := max side native.controls.sideWeight + 1
  let c := max (2 * old.commonBound) (max (2 * native.family.commonBound) (max 512 (96 * Real.exp 1)))
  have raised (i : ℕ) : (native.family.test i).geometry.sideWeight ≤ w := by
    dsimp [w]
    linarith [(native.controls.side_weight_bound i).trans (le_max_right side native.controls.sideWeight)]
  have paysNative : 2 * native.family.commonBound ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have wide : 512 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have clearance : 96 * Real.exp 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨buffer, A, flags, step, enough, angular, parameters, readback, widths, kept⟩ :=
    selectedFamily_onLoweredSideRooms_at_bounded_anchors old native delay bounded raised paysNative wide clearance
      le_rfl (fun i => (native.family.test i).geometry.sidePower_lower) old.bufferBound
  have nativeStart (i : ℕ) : (native.family.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart := by
    rw [(native.family.test i).geometry_backstep, (A.test i).geometry_backstep]
    exact sub_le_sub_right (kept i).2.1 _
  have L : LaterTests joins old mark A flags step :=
    ⟨fun i => concatenatePath (path i) (kept i).1, fun i => (kept i).2.2.1, fun i => (kept i).2.2.2.1,
      fun i => (kept i).2.2.2.2.1.trans (lifts i),
      fun i j held => (congrFun (kept i).2.2.2.2.2.1 j).trans (angles i j held),
      fun i sign j held u past => ((kept i).2.2.2.2.2.2 sign j u past).trans
        (contours i sign j held u ((nativeStart i).trans_lt past) ((kept i).2.2.1.trans_lt past))⟩
  have oldConstant (i : ℕ) : 2 * (old.test i).geometry.constant ≤ c :=
    (mul_le_mul_of_nonneg_left (old.geometry_bound i) (by norm_num)).trans (le_max_left _ _)
  have rates (i : ℕ) (j : Fin m) (u : ℝ) : (A.test i).path.rate j u = (old.test i).path.rate j u :=
    congrFun (congrFun (L.rate i) j) u
  have logs (i : ℕ) (j : Fin m) (u : ℝ) : (A.test i).path.referenceLog j u = (old.test i).path.referenceLog j u :=
    congrFun (congrFun (L.path i).2.1.symm j) u
  have width : ∀ i sign j u, (A.test i).geometry.commonStart < u →
      2 * ((A.test i).geometry.room sign j).sideWidth u ≤ ((old.test i).geometry.room sign j).sideWidth u := by
    intro i sign j u late
    let G := (old.test i).geometry
    have past : (G.room sign j).start < u := (G.common_start sign j).trans_lt ((kept i).2.2.1.trans_lt late)
    have pos := G.rates_positive sign j u past
    have oldPos := G.constant_positive
    have cPos : 0 < c := by linarith [oldConstant i, G.constant_positive]
    have x : 1 ≤ 1 + (old.test i).path.referenceLog j u := by linarith [G.reference_positive sign j j u past]
    have xPos := zero_lt_one.trans_le x
    have hc : G.bufferPower ≤ buffer := (old.buffer_bound i).trans enough
    rw [(widths i sign j u late).1, rates i j u, logs i j u, mul_one_div]
    refine le_trans ?_ (G.side_width_lower sign j u past)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ = (2 * G.constant * (old.test i).path.rate j u) * (1 + (old.test i).path.referenceLog j u) ^ G.bufferPower := by ring
      _ ≤ _ := by
        rw [one_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (oldConstant i) pos.le)
          (pow_le_pow_right₀ x hc) (by positivity) (by positivity)
  have collar : ∀ i sign j, j ∈ joins → ∀ u, (A.test i).geometry.commonStart < u →
      ((A.test i).geometry.room sign j).collarWidth u ≤ ((old.test i).geometry.room sign j).collarWidth u := by
    intro i sign j held u late
    let G := (old.test i).geometry
    have past : (G.room sign j).start < u := (G.common_start sign j).trans_lt ((kept i).2.2.1.trans_lt late)
    have cLe : G.constant ≤ c := by linarith [oldConstant i, G.constant_positive]
    rw [(widths i sign j u late).2, L.angles i j held, rates i j u]
    refine le_trans ?_ (G.collar_width_lower sign j u past)
    exact div_le_div_of_nonneg_left (G.epsilon_positive j).le
      (mul_pos G.constant_positive (sq_pos_of_pos (G.rates_positive sign j u past)))
      (mul_le_mul_of_nonneg_right cLe (sq_nonneg _))
  obtain ⟨B, seed, delay', LB, rooms, readB, inside, keptB, _⟩ := L.exists_cut_inside same angular forward
    (fun i => by
      rw [(parameters i).1]
      exact add_le_add_left ((sides i).trans (le_max_left _ _)) 1)
    (fun i => (parameters i).2.trans_le (old.test i).geometry.sidePower_lower) width collar
    (fun i j unheld => by
      rw [(kept i).2.2.2.2.2.1]
      exact smaller i j unheld)
  refine ⟨B, seed, delay', LB, rooms, readback.trans readB, inside, fun i => ?_⟩
  have startB : (A.test i).geometry.commonStart ≤ (B.test i).geometry.commonStart := by
    rw [(A.test i).geometry_backstep, (B.test i).geometry_backstep]
    exact sub_le_sub_right (keptB i).2.1 _
  exact ⟨concatenatePath (kept i).1 (keptB i).1, (kept i).2.1.trans (keptB i).2.1,
    (keptB i).2.2.1.trans (kept i).2.2.2.2.1, (keptB i).2.2.2.1.trans (kept i).2.2.2.2.2.1,
    fun sign j u past => (congrFun ((keptB i).2.2.2.2 sign j) u).trans
      ((kept i).2.2.2.2.2.2 sign j u (startB.trans_lt past))⟩

#print axioms LaterTests.entering
#print axioms LaterTests.sides
#print axioms LaterTests.exists_cut_inside
#print axioms laterTests_inside_earlier

end Hilbert16.CleanRoom.JointGrowth
