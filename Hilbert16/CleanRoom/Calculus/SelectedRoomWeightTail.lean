import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.RayAgreement
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedRoomWeightRays
import Hilbert16.CleanRoom.Calculus.SelectedRoomWeightService
import Hilbert16.CleanRoom.Calculus.SelectedRoomWeightTracked
import Hilbert16.CleanRoom.Calculus.SharedRoomTests
import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedInside
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawEarlierBandInduction
import Hilbert16.CleanRoom.Tools.JointLawEarlierSideComparisonThreshold
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawRetainedBandBoundaries
import Hilbert16.CleanRoom.Tools.JointLawRetainedBandFamily
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.RequestRooms.AngularRooms
/-! A successor has the side of its served request.
Source: 03-separation.tex:43–54,91–112,142–147,191–205; 04-calculus.tex:34–77. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.Calculation Hilbert16.CleanRoom.RateFamilyPreparation
open Hilbert16.FlagContours Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods
open Hilbert16.InversePackets.DatumEstimates
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
open scoped Topology BigOperators
open private geometry_value from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C Out : PacketCore Tag F n b}
  {R W : PacketRequest m n k b}

variable {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart C} {near : Set (ComplexSpace n)}

theorem contextTests_insideOlderBands_withWeight {ι : Type}
    (old : ControlledPacketTests F b R ι) (A : ControlledPacketTests F b W ι)
    (angular : A.InAngularRooms) (flags : ∀ i, PacketFlagEvaluation C (A.test i))
    (starts : ∀ i, (old.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart)
    (enter : ∀ i sign (j : Fin m) u, 0 < j.val → (A.test i).geometry.commonStart < u →
      ((old.test i).geometry.room sign j).lower u ≤ ((A.test i).geometry.room sign j).lower u)
    (clear : ∀ i sign j u, (A.test i).geometry.commonStart < u →
      ((A.test i).geometry.room sign j).side u + ((A.test i).geometry.room sign j).sideWidth u <
        ((old.test i).geometry.room sign j).upper u) :
    ∃ B : ControlledPacketTests F b W ι, ∃ E : ∀ i, PacketFlagEvaluation C (B.test i),
      B.InAngularRooms ∧ RoomComparisonReadback A B ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((old.test i).geometry.room sign j).domain) ∧
      (∀ i, SamePacketPath (A.test i) (B.test i) ∧
        (B.test i).workingAnchor = (A.test i).workingAnchor ∧
        (B.test i).geometry.commonStart = (A.test i).geometry.commonStart ∧
        (E i).lift = (flags i).lift ∧ (B.test i).geometry.epsilon = (A.test i).geometry.epsilon ∧
        ∀ sign j, ((B.test i).geometry.room sign j).good = ((A.test i).geometry.room sign j).good) ∧
      (∀ N, OrdinaryTaylorControl A N → Nonempty (OrdinaryTaylorControl B N)) ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).collarWidth = ((A.test i).geometry.room sign j).collarWidth) ∧
      ∀ i, (B.test i).geometry.sidePower = (A.test i).geometry.sidePower ∧ (B.test i).path = (A.test i).path ∧
        (B.test i).ordinary = (A.test i).ordinary ∧ (B.test i).geometry.sideWeight = (A.test i).geometry.sideWeight := by
  choose G start det side power epsilon constant error order logPower buffer rooms using fun i =>
    (A.test i).geometry.exists_rooms_inside_older (old.test i).geometry (starts i) (enter i) (clear i)
  obtain ⟨B, tests, threshold, _, taylor⟩ := Hilbert16.CleanRoom.ControlledPacketTests.onSubgeometry A G
    (fun i => (start i).ge) (fun i sign j => (rooms i sign j).1) det side epsilon order error logPower A.commonBound
    (fun i => (constant i).trans_le ((A.geometry_bound i).trans (le_max_left _ _)))
    A.bufferBound (fun i => (buffer i).trans_le (A.buffer_bound i))
  have read (i : ι) {U : Type} (f : ∀ {P : FreePath F}, AngularGeometry P → U) :
      f (B.test i).geometry = f (G i) := geometry_value (tests i).1 (tests i).2.2.1 f
  have same (i : ι) : SamePacketPath (A.test i) (B.test i) := by
    unfold SamePacketPath
    rw [(tests i).1, (tests i).2.1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have domains (i : ι) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain :=
    (read i (fun g => (g.room sign j).domain)).symm ▸ (rooms i sign j).1
  let E (i : ι) : PacketFlagEvaluation C (B.test i) :=
    Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubrooms (flags i)
      (funext (PacketTest.SameInputs.input_eq (same i))) (domains i)
      (fun sign j l z => by rw [read i (fun g => (g.determination sign j).background z l), det i])
      (fun sign j l z => by rw [read i (fun g => (g.determination sign j).logarithm l z), det i])
  have readback : RoomComparisonReadback A B := ⟨threshold, domains, fun i sign j z _ => by
    rw [read i (fun g => (g.determination sign j).logarithm j z), det i],
    fun i => ((read i (fun g => g.sidePower)).trans (power i)).le⟩
  have older (i : ι) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).domain ⊆ ((old.test i).geometry.room sign j).domain :=
    (read i (fun g => (g.room sign j).domain)).symm ▸ (rooms i sign j).2.1
  have sameStart (i : ι) : (B.test i).geometry.commonStart = (A.test i).geometry.commonStart :=
    (read i (fun g => g.commonStart)).trans (start i)
  have anchor (i : ι) : (B.test i).workingAnchor = (A.test i).workingAnchor := by
    rw [(tests i).2.2.2, start i, (A.test i).geometry_backstep]
    ring
  refine ⟨B, E, ?_, readback, older, fun i => ⟨same i, anchor i, sameStart i, rfl,
    (read i (fun g => g.epsilon)).trans (epsilon i),
    fun sign j => (read i (fun g => (g.room sign j).good)).trans (rooms i sign j).2.2.1⟩, taylor,
    fun i sign j => (read i (fun g => (g.room sign j).collarWidth)).trans (rooms i sign j).2.2.2.2.2.1,
    fun i => ⟨(read i (fun g => g.sidePower)).trans (power i), (tests i).1, (tests i).2.1, (read i (fun g => g.sideWeight)).trans (side i)⟩⟩
  obtain ⟨p, weight, h⟩ := angular
  refine ⟨p, weight, fun i => ?_⟩
  have original := h i
  refine ⟨fun j => (read i (fun g => g.epsilon j)).trans ((congrFun (epsilon i) j).trans (original.1 j)),
    (read i (fun g => g.sideWeight)).trans ((side i).trans original.2.1), ?_, ?_, ?_⟩
  · intro sign j u after
    rw [(B.test i).geometry.common_start sign j, sameStart i, ← (A.test i).geometry.common_start sign j] at after
    obtain ⟨upper, width⟩ := original.2.2.1 sign j u after
    rw [read i (fun g => (g.room sign j).side u), read i (fun g => (g.room sign j).sideWidth u),
      read i (fun g => (g.room sign j).upper u), read i (fun g => g.constant), read i (fun g => g.bufferPower),
      (rooms i sign j).2.2.2.1, (rooms i sign j).2.2.2.2.1, constant i, buffer i, (tests i).1]
    exact ⟨((rooms i sign j).2.2.2.2.2.2.2 u).trans upper, width⟩
  · rw [read i (fun g => g.sidePower), read i (fun g => g.bufferPower), power i, buffer i]
    exact original.2.2.2.1
  · intro sign j root u after
    rw [(B.test i).geometry.common_start sign j, sameStart i, ← (A.test i).geometry.common_start sign j] at after
    rw [read i (fun g => (g.room sign j).lower u), (tests i).1]
    exact (original.2.2.2.2 sign j root u after).trans ((rooms i sign j).2.2.2.2.2.2.1 u)

set_option maxHeartbeats 3000000 in
theorem LaterTests.exists_cut_inside_on_tail_withWeight {joins : Finset (Fin m)} {delay : ℝ} {old : ControlledPacketTests F b R ℕ}
    {mark : ∀ i, PacketFlagEvaluation Out (old.test i)} {A : ControlledPacketTests F b W ℕ}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (same : SameFrame C Out)
    (L : LaterTests joins old mark A seed delay) (angular : A.InAngularRooms) (forward : old.UniformClockFreeThresholds)
    (far : Tendsto (fun i => (old.test i).workingAnchor) atTop atTop)
    (sideMargin : ∀ i, (old.test i).geometry.sideWeight + 1 ≤ (A.test i).geometry.sideWeight)
    (power : ∀ i, (A.test i).geometry.sidePower ≤ (old.test i).geometry.sidePower)
    (width : ∀ i sign j u, (A.test i).geometry.commonStart < u →
      2 * ((A.test i).geometry.room sign j).sideWidth u ≤ ((old.test i).geometry.room sign j).sideWidth u)
    (collar : ∀ i sign j, j ∈ joins → ∀ u, (A.test i).geometry.commonStart < u →
      ((A.test i).geometry.room sign j).collarWidth u ≤ ((old.test i).geometry.room sign j).collarWidth u)
    (smaller : ∀ i j, j ∉ joins → 2 * (A.test i).geometry.epsilon j ≤ (old.test i).geometry.epsilon j) :
    ∃ (N : ℕ) (B : ControlledPacketTests F b W ℕ) (seed' : ∀ i, PacketFlagEvaluation C (B.test i)),
      LaterTests joins (old.reindex fun q => q + N) (fun i => mark (i + N)) B seed' (delay + 0) ∧ B.InAngularRooms ∧
      RoomComparisonReadback (A.reindex fun q => q + N) B ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((old.test (i + N)).geometry.room sign j).domain) ∧
      (∀ i, SamePacketPath (A.test (i + N)) (B.test i) ∧ (A.test (i + N)).workingAnchor ≤ (B.test i).workingAnchor ∧
        (seed' i).lift = (seed (i + N)).lift ∧ (B.test i).geometry.epsilon = (A.test (i + N)).geometry.epsilon ∧
        ∀ sign j, ((B.test i).geometry.room sign j).good = ((A.test (i + N)).geometry.room sign j).good) ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).collarWidth = ((A.test (i + N)).geometry.room sign j).collarWidth) ∧
      ∀ i, (B.test i).geometry.sidePower = (A.test (i + N)).geometry.sidePower ∧
        (B.test i).path = (A.test (i + N)).path ∧ (B.test i).ordinary = (A.test (i + N)).ordinary ∧
        (B.test i).geometry.sideWeight = (A.test (i + N)).geometry.sideWeight := by
  obtain ⟨H, numerical, comparisons⟩ := earlierSideComparison_threshold old
  have clockFree : H.ClockFree := fun e used => (numerical e used).clockFree
  have names (e : RateExpression m × ℝ) (used : e ∈ H.comparisons) := (numerical e used).mem_threshold old
  obtain ⟨NH, ready⟩ := forward H clockFree names (R.backstep + 1) le_rfl
  obtain ⟨uOld, smallOld⟩ := eventually_atTop.mp
    (old.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
  obtain ⟨uNew, smallNew⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  obtain ⟨Nf, hNf⟩ := eventually_atTop.mp (far.eventually (eventually_ge_atTop (max uOld uNew + R.backstep)))
  let N := max NH Nf
  let d : ℝ := 0
  have dPositive : 0 ≤ d := le_rfl
  obtain ⟨B, flags, LB, rooms, readB, cuts⟩ :=
    (L.reindexTail N).cut (inAngularRooms_reindex angular fun q => q + N) d dPositive
  have bounds (i : ℕ) (sign : Bool) (u : ℝ) (past : (B.test i).geometry.commonStart < u) :
      let T := old.test (i + N)
      let U := B.test i
      ∀ j : Fin m,
        (0 < j.val → (T.geometry.room sign j).lower u ≤ (U.geometry.room sign j).lower u) ∧
        (U.geometry.room sign j).lower u < (T.geometry.room sign j).side u ∧
        atHeight sign u ((U.geometry.room sign j).good u) ∈ (T.geometry.room sign j).domain ∧
        (U.geometry.room sign j).side u + (U.geometry.room sign j).sideWidth u < (T.geometry.room sign j).upper u := by
    dsimp only
    let T := old.test (i + N)
    let U := B.test i
    have cutI := (cuts i).2.2
    have oldPast : T.geometry.commonStart < u := (LB.starts i).trans_lt past
    have alignedPast : (A.test (i + N)).geometry.commonStart < u :=
      ((le_add_of_nonneg_right dPositive).trans_eq cutI.start.symm).trans_lt past
    have after : T.geometry.commonStart + d ≤ u := by
      have h : T.geometry.commonStart + d ≤ (A.test (i + N)).geometry.commonStart + d := by
        linarith only [L.starts (i + N)]
      exact (h.trans_eq cutI.start.symm).trans past.le
    have cutT := T.geometry_backstep
    have numericalReady : H.Ready T.path u := by
      apply ready (i + N) ((le_max_left _ _).trans (Nat.le_add_left _ _)) u
      change T.workingAnchor - (R.backstep + 1) ≤ u
      dsimp only [d] at after
      linarith
    have afterFloor : max uOld uNew ≤ u := by
      have anchor := hNf (i + N) ((le_max_right _ _).trans (Nat.le_add_left _ _))
      change max uOld uNew + R.backstep ≤ T.workingAnchor at anchor
      dsimp only [d] at after
      linarith
    have oldErr : T.geometry.error.value u ≤ 1 / 100 :=
      (old.geometry_error_bound (i + N) u (T.geometry_backstep ▸ oldPast.le)).trans
        (smallOld u ((le_max_left _ _).trans afterFloor)).le
    have newErr : U.geometry.error.value u ≤ 1 := by
      rw [cutI.error]
      exact (A.geometry_error_bound (i + N) u ((A.test (i + N)).geometry_backstep ▸ alignedPast.le)).trans
        (smallNew u ((le_max_right _ _).trans afterFloor)).le
    have p : U.geometry.sidePower ≤ T.geometry.sidePower := cutI.sidePower.trans_le (power (i + N))
    have margin : T.geometry.sideWeight + 1 ≤ U.geometry.sideWeight :=
      (sideMargin (i + N)).trans_eq cutI.sideWeight.symm
    have sideWidths j : 2 * (U.geometry.room sign j).sideWidth u ≤ (T.geometry.room sign j).sideWidth u := by
      rw [congrFun (cutI.rooms sign j).2.2.2.2.2 u]
      exact width (i + N) sign j u alignedPast
    have collarWidths (j : Fin m) (held : j ∈ joins) :
        (U.geometry.room sign j).collarWidth u ≤ (T.geometry.room sign j).collarWidth u := by
      rw [congrFun (cutI.rooms sign j).2.2.2.2.1 u]
      exact collar (i + N) sign j held u alignedPast
    have smallerAngles (j : Fin m) (unheld : j ∉ joins) : 2 * U.geometry.epsilon j ≤ T.geometry.epsilon j := by
      rw [cutI.epsilon]
      exact smaller (i + N) j unheld
    obtain ⟨log, cosine, scales, paid⟩ := comparisons (i + N) sign u oldPast numericalReady
    exact earlierBand_boundaries_from_sideComparisons T.geometry U.geometry sign u oldPast past
      (fun j positive covered => LB.entering same i sign j u positive past collarWidths smallerAngles
        covered (oldErr.trans (by norm_num)))
      (LB.sides same i sign u past margin p oldErr (by
        have oldAt : ((old.reindex fun q => q + N).test i).geometry.error.value u ≤ 1 / 100 := oldErr
        linarith only [oldAt, newErr]) log cosine scales sideWidths paid)
  obtain ⟨E, final, angularE, readE, inside, kept, _, collarWidth, powers⟩ :=
    contextTests_insideOlderBands_withWeight (old.reindex fun q => q + N) B rooms flags LB.starts
    (fun i sign j u positive past => (bounds i sign u past j).1 positive)
    (fun i sign j u past => (bounds i sign u past j).2.2.2)
  refine ⟨N, E, final, ⟨fun i => concatenatePath (LB.path i) (kept i).1,
    fun i => (LB.starts i).trans_eq (kept i).2.2.1.symm, fun i => (kept i).2.1.trans_le (LB.anchors i),
    fun i => (kept i).2.2.2.1.trans (LB.lifts i),
    fun i j held => (congrFun (kept i).2.2.2.2.1 j).trans (LB.angles i j held),
    fun i sign j held u past => (congrFun ((kept i).2.2.2.2.2 sign j) u).trans
      (LB.contours i sign j held u ((kept i).2.2.1 ▸ past))⟩, angularE, readB.trans readE, inside, fun i => ?_,
    fun i sign j => (collarWidth i sign j).trans ((cuts i).2.2.rooms sign j).2.2.2.2.1,
    fun i => ⟨(powers i).1.trans (cuts i).2.2.sidePower, (powers i).2.1.trans (cuts i).2.2.path,
      (powers i).2.2.1.trans (cuts i).2.2.ordinary, (powers i).2.2.2.trans (cuts i).2.2.sideWeight⟩⟩
  have cutI := (cuts i).2.2
  exact ⟨concatenatePath (cuts i).1 (kept i).1,
    ((le_add_of_nonneg_right dPositive).trans_eq cutI.anchor.symm).trans_eq (kept i).2.1.symm,
    (kept i).2.2.2.1.trans (cuts i).2.1, (kept i).2.2.2.2.1.trans cutI.epsilon,
    fun sign j => ((kept i).2.2.2.2.2 sign j).trans (cutI.rooms sign j).2.1⟩

def ServesWithHistoryAtWeight (V : ServedChart C) (near : Set (ComplexSpace n)) (W : PacketRequest m n k b) (gap weight : ℝ) :
    Prop :=
  ∀ {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι} {O : StripTests n b ι}
    {box : Set (ComplexSpace n)}, Tracked V near A O box → R.backstep < W.backstep → box ⊆ W.ordinary.larger →
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ {κ : Type} (index : κ → ι) (lower time : κ → ℝ),
      (∀ a, (A.test (index a)).workingAnchor - R.backstep < lower a - gap) → (∀ a, lower a < time a) →
      (∀ a, far.Ready (A.test (index a)).path (lower a - gap)) → (∀ a, far.Ready (A.test (index a)).path (time a)) →
      ∃ (B : ControlledPacketTests F b W κ) (E : ∀ a, PacketFlagEvaluation C (B.test a)),
        Tracked V near B (O.reindex index) box ∧ B.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧
          CommonFar B B.threshold ∧ ∀ a, (B.test a).path = (A.test (index a)).path ∧
            lower a ≤ (B.test a).geometry.commonStart ∧ (B.test a).geometry.commonStart < time a ∧
            (B.test a).geometry.epsilon = W.maximumJoinEpsilon ∧ (B.test a).geometry.sidePower = V.power ∧
            (E a).lift = V.mark (B.test a).path.freeLog ∧ (B.test a).geometry.sideWeight ≤ weight

set_option maxHeartbeats 1500000 in
theorem Tracked.servesWithHistoryAtWeight_of_rays {gap weight : ℝ} (gap0 : 0 ≤ gap)
    (rays : ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
      R.backstep < W.backstep →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep)) →
      ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
      box ⊆ W.ordinary.larger → (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
      O.SlowAfter O.start →
      ∃ far : RateThreshold m, CommonFar A far ∧ ∃ Y : RoomRays V.chart V.mark V.power W A O far gap,
        ∀ a, (Y.actual.test a).geometry.sideWeight ≤ weight) :
    ServesWithHistoryAtWeight V near W gap weight := by
  unfold ServesWithHistoryAtWeight
  intro R ι A O box T shorter within
  obtain ⟨far, common, Y, weightY⟩ := rays A shorter T.explicit O box T.compact T.inside within T.range T.slow
  refine ⟨far, common, fun {κ} index lower time early before readyEarly ready => ?_⟩
  have late (a : κ) : (A.test (index a)).workingAnchor - R.backstep ≤ lower a := by linarith [early a]
  let point (a : κ) : RealPoint V.chart A O far gap := RealPoint.ofEarly gap0 (index a) (time a) (lower a) (before a)
    (early a) ((T.started (index a)).trans (early a).le) (T.ray (index a) (early a).le) (readyEarly a) (ready a)
  let U := Y.actual.reindex point
  have starts (a : κ) : lower a ≤ (U.test a).geometry.commonStart := Y.started (point a)
  have oldCut (a : κ) : (A.test (index a)).workingAnchor - R.backstep ≤ (U.test a).geometry.commonStart :=
    (late a).trans (starts a)
  have startQ (a : κ) : (A.test (index a)).path.start ≤ (U.test a).geometry.commonStart :=
    (A.test (index a)).path_backstep.trans (oldCut a)
  have sources (a : κ) (t : ℝ) : packetRealSourcePath (U.test a) t = packetRealSourcePath (A.test (index a)) t := by
    rw [T.source]
    change Fin.append ((Y.actual.test (point a)).ordinary.real_reference t) _ = _
    unfold freePathInput
    rw [Y.ordinary (point a), O.test_reference]
    congr 1
    funext l
    change (Complex.exp ((Y.actual.test (point a)).path.freeLog t l)).re = _
    rw [Y.free_log (point a)]
  have agrees (a : κ) : AgreesAfter (U.test a).path (A.test (index a)).path (U.test a).geometry.commonStart :=
    AgreesAfter.of_backgrounds (Y.free_log (point a)).symm (Y.anchor (point a)).symm
      ((T.explicit (index a)).free_marks.symm.trans (Y.marks (point a)).symm)
      (fun l => (Y.free_reference (point a) l).symm)
      (fun u past => by
        have new := (Y.references (point a) u ((U.test a).geometry_backstep ▸ past)).2
        have old := (T.references (index a) u ((oldCut a).trans_lt past)).2
        rw [old]
        refine Eq.trans ?_ new.symm
        exact congrArg V.chart.realBackgroundFunction (sources a u).symm)
      (U.test a).geometry.path_start (startQ a)
  obtain ⟨B, E, tracked, angular, taylor, rates, data⟩ := Y.exists_trackedWithWeight T.compact T.inside T.range T.slow point
    (fun a => (A.test (index a)).path) agrees startQ (fun a => T.whole (index a))
    fun a => (T.explicit (index a)).mono (oldCut a)
  refine ⟨B, E, tracked, angular, taylor, rates, fun a => ?_⟩
  obtain ⟨path, start, joins, power, lift, side⟩ := data a
  refine ⟨path, ?_, ?_, joins, power, ?_, side.trans_le (weightY _)⟩
  · rw [start]
    exact starts a
  · rw [start]
    exact Y.before (point a)
  · rw [lift, Y.lifts (point a), path]

theorem Tracked.servesWithHistoryAtWeight_of_class (S : RoomService V near) (anchors : PacketRegimeWitness C₀)
    (bound : ℕ) (jet : W.jetOrder ≤ bound) (taylor : W.taylorOrder ≤ bound)
    (below : ∀ j, W.maximumJoinEpsilon j ≤ S.ceiling bound j) :
    ∃ gap : ℝ, 0 ≤ gap ∧ ∀ Q : PacketRequest m n k b, W.SameBeforeCeiling Q →
      (∀ j, Q.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) → ∃ w, ServesWithHistoryAtWeight V near Q gap w := by
  obtain ⟨lead, lead0, serves⟩ := S.servesRoomsWith bound W jet taylor below
  refine ⟨lead + 1 + 1, by linarith, fun Q same angles => ?_⟩
  obtain ⟨side, rooms⟩ := serves Q same angles
  exact ⟨side, Tracked.servesWithHistoryAtWeight_of_rays (by linarith)
    (roomRays_of_explicitAtWithWeight S.neighbourhood lead0 rooms.startsAtWithWeight
      (S.slow V.order) V.room anchors)⟩

set_option maxHeartbeats 4000000 in
theorem Tracked.exists_inside_on_tail_atWeight {V : ServedChart C} {near : Set (ComplexSpace n)} {history weight : ℝ}
    (history0 : 0 ≤ history) (serve : ServesWithHistoryAtWeight V near W history weight) {A : ControlledPacketTests F b R ℕ}
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)} (T : Tracked V near A O box)
    (forward : A.UniformClockFreeThresholds) (far : Tendsto (fun i => (A.test i).workingAnchor) atTop atTop)
    (E : ∀ i, PacketFlagEvaluation C (A.test i)) (lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog)
    {eps : Fin m → ℝ} (angles : ∀ i j, (A.test i).geometry.epsilon j = eps j) {K : ℝ} (low : 2 ≤ K)
    (high : K ≤ V.power) (powers : ∀ i, K ≤ (A.test i).geometry.sidePower) {joins : Finset (Fin m)}
    (shorter : R.backstep < W.backstep) (within : box ⊆ W.ordinary.larger)
    (margin : ∀ i, (A.test i).geometry.sideWeight + 1 ≤ W.minimumSideWeight)
    (held : ∀ j ∈ joins, W.maximumJoinEpsilon j = eps j)
    (halved : ∀ j, j ∉ joins → 2 * W.maximumJoinEpsilon j ≤ eps j) (wait : ℝ) :
    ∃ (N : ℕ) (index : ℕ → ℕ) (B : ControlledPacketTests F b W ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)),
      (∀ q, index q = q + N) ∧
      LaterTests joins (A.reindex index) (fun i => E (index i)) B seed (max wait 0 + history + W.backstep + 3) ∧
      Tracked V near B (O.reindex index) box ∧ B.InAngularRooms ∧ CommonFar B B.threshold ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((A.test (index i)).geometry.room sign j).domain) ∧
      ∀ i, (B.test i).path = (A.test (index i)).path ∧
        (A.test (index i)).geometry.commonStart + wait ≤ (B.test i).geometry.commonStart ∧
        (B.test i).geometry.sidePower = K ∧ (B.test i).geometry.epsilon = W.maximumJoinEpsilon ∧ (B.test i).geometry.sideWeight = weight := by
  have same : SameFrame C C := ⟨rfl, rfl, rfl, rfl⟩
  -- the far threshold of the service holds from the cut on, on a tail
  obtain ⟨farRay, common, serveAt⟩ := serve T shorter within
  obtain ⟨N₀, ready₀⟩ := forward farRay common.clockFree common.expressions R.backstep (by linarith)
  let A₀ := A.reindex fun q => q + N₀
  let O₀ := O.reindex fun q => q + N₀
  have T₀ : Tracked V near A₀ O₀ box := T.reindex _
  have forward₀ : A₀.UniformClockFreeThresholds := uniformClockFree_tail forward fun q => Nat.le_add_right q N₀
  have far₀ : Tendsto (fun i => (A₀.test i).workingAnchor) atTop atTop := far.comp (tendsto_add_atTop_nat N₀)
  have readyTail (i : ℕ) (u : ℝ) (late : (A₀.test i).geometry.commonStart ≤ u) : farRay.Ready (A₀.test i).path u :=
    ready₀ (i + N₀) (Nat.le_add_left _ _) u ((A₀.test i).geometry_backstep.symm.le.trans late)
  -- the lower ends a history after the waiting time past the common start
  let gap := max wait 0 + history + 1
  have wait0 : 0 ≤ max wait 0 := le_max_right wait 0
  have gapPositive : 0 ≤ gap := by dsimp only [gap]; linarith
  let lower (i : ℕ) := (A₀.test i).geometry.commonStart + gap
  obtain ⟨B₁, E₁, T₁, angular₁, _, rates₁, facts₁⟩ :=
    serveAt (κ := ℕ) (fun q => q + N₀) lower (fun i => lower i + 1)
    (fun i => by
      have cut := (A₀.test i).geometry_backstep
      show (A₀.test i).workingAnchor - R.backstep < lower i - history
      dsimp only [lower, gap]
      linarith)
    (fun i => lt_add_one _)
    (fun i => readyTail i _ (by dsimp only [lower, gap]; linarith))
    (fun i => readyTail i _ (by dsimp only [lower, gap]; linarith))
  have path₁ (i : ℕ) : (B₁.test i).path = (A₀.test i).path := (facts₁ i).1
  have start₁ (i : ℕ) : (A₀.test i).geometry.commonStart + gap ≤ (B₁.test i).geometry.commonStart := (facts₁ i).2.1
  have before₁ (i : ℕ) : (B₁.test i).geometry.commonStart < (A₀.test i).geometry.commonStart + gap + 1 :=
    (facts₁ i).2.2.1
  have eps₁ (i : ℕ) : (B₁.test i).geometry.epsilon = W.maximumJoinEpsilon := (facts₁ i).2.2.2.1
  have power₁ (i : ℕ) : (B₁.test i).geometry.sidePower = V.power := (facts₁ i).2.2.2.2.1
  have lift₁ (i : ℕ) : (E₁ i).lift = V.mark (B₁.test i).path.freeLog := (facts₁ i).2.2.2.2.2.1
  have forward₁ := uniformForward_onPath forward₀ rates₁ path₁
    (fun i => (le_add_of_nonneg_right gapPositive).trans (start₁ i))
  have far₁ : Tendsto (fun i => (B₁.test i).workingAnchor) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) (tendsto_atTop_add_const_right _ (-R.backstep) far₀)
    show (A₀.test i).workingAnchor + -R.backstep ≤ (B₁.test i).workingAnchor
    have h := start₁ i
    rw [(A₀.test i).geometry_backstep, (B₁.test i).geometry_backstep] at h
    linarith [W.backstep_positive]
  -- the lowered sides one unit after the common start, on a further tail
  let c := max (2 * A.commonBound) (max (2 * B₁.commonBound) (max 512 (96 * Real.exp 1)))
  obtain ⟨N₂, power, B₂, E₂, enough, angular₂, parameters, read₂, widths, facts₂, _, _⟩ :=
    loweredSideRooms_on_tail B₁ forward₁ far₁ E₁ W.maximumJoinEpsilon_positive (fun i j => congrFun (eps₁ i) j)
      (w := weight) (c := c) (K := K) (κ := 0) (fun i => (facts₁ i).2.2.2.2.2.2) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) low le_rfl
      (fun i => by rw [add_zero, power₁ i]; exact high) A.bufferBound
  let A₂ := A₀.reindex fun q => q + N₂
  let O₂ := O₀.reindex fun q => q + N₂
  have T₂ : Tracked V near A₂ O₂ box := T₀.reindex _
  have forward₂ : A₂.UniformClockFreeThresholds := uniformClockFree_tail forward₀ fun q => Nat.le_add_right q N₂
  have far₂ : Tendsto (fun i => (A₂.test i).workingAnchor) atTop atTop := far₀.comp (tendsto_add_atTop_nat N₂)
  have angles₂ (i : ℕ) (j : Fin m) : (A₂.test i).geometry.epsilon j = eps j := angles (i + N₂ + N₀) j
  have path₂ (i : ℕ) : (B₂.test i).path = (A₂.test i).path := (facts₂ i).1.trans (path₁ (i + N₂))
  have start₂ (i : ℕ) : (A₂.test i).geometry.commonStart + gap ≤ (B₂.test i).geometry.commonStart := by
    have h : (A₂.test i).geometry.commonStart + gap ≤ (B₁.test (i + N₂)).geometry.commonStart := start₁ (i + N₂)
    rw [(facts₂ i).2.2.2.1]
    linarith
  have eps₂ (i : ℕ) : (B₂.test i).geometry.epsilon = W.maximumJoinEpsilon :=
    (facts₂ i).2.2.2.2.2.1.trans (eps₁ (i + N₂))
  let E₀ : ∀ i, PacketFlagEvaluation C (A₂.test i) := fun i => E (i + N₂ + N₀)
  have L₀ : LaterTests ∅ A₂ E₀ B₂ E₂ (max wait 0 + history + W.backstep + 3) := by
    refine ⟨fun i => ?_, fun i => (le_add_of_nonneg_right gapPositive).trans (start₂ i), fun i => ?_, fun i => ?_,
      fun _ j none => absurd none (Finset.notMem_empty j), fun _ _ j none => absurd none (Finset.notMem_empty j)⟩
    · have ordinary : (A₂.test i).ordinary.value = (B₂.test i).ordinary.value := by
        rw [T₂.ordinary i, (facts₂ i).2.1, T₁.ordinary (i + N₂)]
        exact (O₂.test_value _ _).trans (O₀.test_value _ _).symm
      unfold SamePacketPath
      rw [path₂ i]
      exact ⟨rfl, rfl, rfl, rfl, rfl, ordinary⟩
    · have before : (B₁.test (i + N₂)).geometry.commonStart < (A₂.test i).geometry.commonStart + gap + 1 :=
        before₁ (i + N₂)
      rw [(B₁.test (i + N₂)).geometry_backstep, (A₂.test i).geometry_backstep] at before
      rw [(facts₂ i).2.2.1]
      dsimp only [gap] at before
      linarith [R.backstep_positive]
    · rw [(facts₂ i).2.2.2.2.1, lift₁ (i + N₂), path₁ (i + N₂)]
      exact (lifts (i + N₂ + N₀)).symm
  have sideMargin (i : ℕ) : (A₂.test i).geometry.sideWeight + 1 ≤ (B₂.test i).geometry.sideWeight := by
    rw [(parameters i).1]
    exact (margin (i + N₂ + N₀)).trans ((B₁.test 0).side_weight_guard.trans (facts₁ 0).2.2.2.2.2.2)
  have power₂ (i : ℕ) : (B₂.test i).geometry.sidePower ≤ (A₂.test i).geometry.sidePower :=
    (parameters i).2.trans_le (powers (i + N₂ + N₀))
  have constant (i : ℕ) : 2 * (A₂.test i).geometry.constant ≤ c :=
    (mul_le_mul_of_nonneg_left (A.geometry_bound (i + N₂ + N₀)) (by norm_num)).trans (le_max_left _ _)
  have before (i : ℕ) {u : ℝ} (late : (B₂.test i).geometry.commonStart < u) : (A₂.test i).geometry.commonStart < u :=
    ((le_add_of_nonneg_right gapPositive).trans (start₂ i)).trans_lt late
  have width : ∀ i sign j u, (B₂.test i).geometry.commonStart < u →
      2 * ((B₂.test i).geometry.room sign j).sideWidth u ≤ ((A₂.test i).geometry.room sign j).sideWidth u := by
    intro i sign j u late
    rw [(widths i sign j u late).1, path₂ i]
    exact twice_width_le_sideWidth _ sign j (before i late) (constant i)
      ((A.buffer_bound (i + N₂ + N₀)).trans enough)
  have collar : ∀ i sign j, j ∈ joins → ∀ u, (B₂.test i).geometry.commonStart < u →
      ((B₂.test i).geometry.room sign j).collarWidth u ≤ ((A₂.test i).geometry.room sign j).collarWidth u := by
    intro i sign j here u late
    rw [(widths i sign j u late).2, eps₂ i, held j here, path₂ i, ← angles₂ i j]
    exact width_le_collarWidth _ sign j (before i late)
      (by linarith [constant i, (A₂.test i).geometry.constant_positive])
  -- the kept contours, on a further tail
  obtain ⟨N₃, B₃, E₃, L₃, angular₃, read₃, facts₃⟩ := L₀.exists_contours_on_tail (joins := joins) same angular₂
    forward₂ far₂ sideMargin power₂ width
    (fun i j => by
      rw [eps₂ i, angles₂ i j]
      by_cases here : j ∈ joins
      · exact (held j here).le
      · linarith [halved j here, W.maximumJoinEpsilon_positive j])
    (fun i j here => by rw [eps₂ i, angles₂ i j]; exact held j here)
  let A₃ := A₂.reindex fun q => q + N₃
  have forward₃ : A₃.UniformClockFreeThresholds := uniformClockFree_tail forward₂ fun q => Nat.le_add_right q N₃
  have far₃ : Tendsto (fun i => (A₃.test i).workingAnchor) atTop atTop := far₂.comp (tendsto_add_atTop_nat N₃)
  have angles₃ (i : ℕ) (j : Fin m) : (A₃.test i).geometry.epsilon j = eps j := angles₂ (i + N₃) j
  have later₃ (i : ℕ) {u : ℝ} (late : (B₃.test i).geometry.commonStart < u) :
      (B₂.test (i + N₃)).geometry.commonStart < u := by
    rw [(facts₃ i).2.2.start] at late
    linarith
  -- the later bands inside the earlier ones, on a last tail
  obtain ⟨N₄, B, seed, L, angular, readB, inside, facts, _, kept⟩ := L₃.exists_cut_inside_on_tail_withWeight same angular₃ forward₃
    far₃ (fun i => (sideMargin (i + N₃)).trans_eq (facts₃ i).2.2.sideWeight.symm)
    (fun i => (facts₃ i).2.2.sidePower.trans_le (power₂ (i + N₃)))
    (fun i sign j u late => by
      rw [congrFun ((facts₃ i).2.2.rooms sign j).2.2.2.2.2 u]
      exact width (i + N₃) sign j u (later₃ i late))
    (fun i sign j here u late => by
      rw [congrFun ((facts₃ i).2.2.rooms sign j).2.2.2.2.1 u]
      exact collar (i + N₃) sign j here u (later₃ i late))
    (fun i j here => by
      rw [(facts₃ i).2.2.epsilon, eps₂ (i + N₃), angles₃ i j]
      exact halved j here)
  let index : ℕ → ℕ := fun q => q + N₄ + N₃ + N₂ + N₀
  have pathB (i : ℕ) : (B.test i).path = (A.test (index i)).path :=
    (kept i).2.1.trans ((facts₃ (i + N₄)).2.2.path.trans (path₂ (i + N₄ + N₃)))
  have startB (i : ℕ) :
      (A₂.test (i + N₄ + N₃)).geometry.commonStart + gap ≤ (B.test i).geometry.commonStart := by
    refine (start₂ (i + N₄ + N₃)).trans ?_
    have first : (B₂.test (i + N₄ + N₃)).geometry.commonStart ≤ (B₃.test (i + N₄)).geometry.commonStart := by
      rw [(facts₃ (i + N₄)).2.2.start]
      linarith
    refine first.trans ?_
    rw [(B₃.test (i + N₄)).geometry_backstep, (B.test i).geometry_backstep]
    exact sub_le_sub_right (facts i).2.1 _
  have laterB (i : ℕ) :
      (A₂.test (i + N₄ + N₃)).workingAnchor - R.backstep ≤ (B.test i).workingAnchor - W.backstep := by
    rw [← (A₂.test (i + N₄ + N₃)).geometry_backstep, ← (B.test i).geometry_backstep]
    exact (le_add_of_nonneg_right gapPositive).trans (startB i)
  have ordinaryB (i : ℕ) : (B.test i).ordinary = (O.reindex index).test W.jetOrder i :=
    (kept i).2.2.1.trans ((facts₃ (i + N₄)).2.2.ordinary.trans
      ((facts₂ (i + N₄ + N₃)).2.1.trans (T₁.ordinary (i + N₄ + N₃ + N₂))))
  have names : B.threshold = B₁.threshold := readB.threshold.trans (read₃.threshold.trans read₂.threshold)
  have commonB : CommonFar B B.threshold := by
    unfold CommonFar at rates₁ ⊢
    rw [names]
    exact rates₁
  have waitLe : wait ≤ gap := by dsimp only [gap]; linarith [le_max_left wait 0]
  refine ⟨N₄ + N₃ + N₂ + N₀, index, B, seed, fun q => by show q + N₄ + N₃ + N₂ + N₀ = _; omega,
    L.of_delay_le (by linarith), (T.reindex index).of_later pathB ordinaryB laterB, angular,
    commonB, fun i sign j => inside i sign j, fun i => ⟨pathB i, ?_, ?_, ?_, ?_⟩⟩
  · exact (add_le_add le_rfl waitLe).trans (startB i)
  · exact (kept i).1.trans ((facts₃ (i + N₄)).2.2.sidePower.trans (parameters (i + N₄ + N₃)).2)
  · exact (facts i).2.2.2.1.trans ((facts₃ (i + N₄)).2.2.epsilon.trans (eps₂ (i + N₄ + N₃)))
  · exact (kept i).2.2.2.trans ((facts₃ (i + N₄)).2.2.sideWeight.trans (parameters (i + N₄ + N₃)).1)

end Hilbert16.CleanRoom.JointGrowth

#print axioms Hilbert16.CleanRoom.JointGrowth.Tracked.servesWithHistoryAtWeight_of_class
#print axioms Hilbert16.CleanRoom.JointGrowth.Tracked.exists_inside_on_tail_atWeight
