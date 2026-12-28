import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.EnteringReadyWindows
import Hilbert16.CleanRoom.Calculus.EnteringServedTrials
import Hilbert16.CleanRoom.Calculus.EnteringWindowReads
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.NestedContours
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedSheetServing
import Hilbert16.CleanRoom.Calculus.ReadingWindowFrames
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowReadingCut
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.RequestRooms.AngularRooms
/-! # The longer old answer for a sheet trial

The longer serving starts before the reading cut by the reserve of the
old answer. The same strip supplies the earlier service lead, with no
change in the target value or the chosen free path.
Source: `03-separation.tex:91–147`; `04-calculus.tex:34–77,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {near near' : Set (ComplexSpace n)} {order jets : ℕ}
  {n₀ : ℕ} {b₀ : Space n₀} {R Q : PacketRequest m n₀ k b₀} {ι : Type}
  {A : ControlledPacketTests F b₀ R ι} {B : ControlledPacketTests F b₀ Q ι}
  {W : PacketRequest m n k b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
  {power side inner lead step span : ℝ}

/-- Select a serving at prescribed starts on the earlier strips. The
rate and gap threshold certifies the whole interval needed at each start. -/
theorem WindowServesRoomsAt.serve_atStarts {depth : RayDepth C}
    (service : WindowServesRoomsAt C mark order power near depth jets W side lead)
    (weight : side ≤ Q.minimumSideWeight) (joins : ∀ j, 4 * Q.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j)
    (jet : jets ≤ Q.jetOrder) (taylor : jets ≤ Q.taylorOrder)
    (angular : B.InAngularRooms) (explicit : ∀ i, ExplicitPath (B.test i).path ((B.test i).workingAnchor - Q.backstep))
    (shape : LeftSlack.BlockShape F) (less : inner < power)
    (sidePowers : ∀ i, (B.test i).geometry.sidePower ≤ inner)
    (X : WindowFrameTrials C near' order B) (fit : X.box ⊆ near) (oldRoom : X.box ⊆ W.ordinary.larger)
    (step0 : 0 ≤ step) (stepLead : lead ≤ step) (span0 : 0 ≤ span)
    (strip : ∀ i, X.start i = (X.point i).re - span)
    (early : ∀ i, (B.test i).geometry.commonStart + span + 3 < (X.point i).re)
    (time : ι → ℝ) (start : ∀ i, X.start i ≤ time i - step) (past : ∀ i, time i < (X.point i).re)
    (anchor : ∀ i, (B.test i).path.anchor - W.backstep ≤ time i) :
    let later := X.later time (fun i => (start i).trans (sub_le_self _ step0)) past
    ∃ gate : RateThreshold m, CommonFar B gate ∧
      ∃ (κ : Type) (pick : κ → ι) (S : WindowFrameServing C mark power W (later.reindex pick)),
        FloorAfterStarts S.actual ∧
        (∀ a, (S.actual.test a).geometry.commonStart = time (pick a)) ∧
        ∀ i, gate.Ready (B.test i).path (X.point i).re → i ∈ range pick := by
  dsimp only
  let later := X.later time (fun i => (start i).trans (sub_le_self _ step0)) past
  obtain ⟨initial, commonInitial, _, _, serve⟩ :=
    service B weight joins jet taylor angular explicit inner less sidePowers later fit oldRoom anchor
  obtain ⟨gate, common, live⟩ := controlledFamily_ready_entering_window_of_explicit B shape explicit span0 commonInitial
  let κ := {i : ι // gate.Ready (B.test i).path (X.point i).re}
  let pick : κ → ι := Subtype.val
  have leads (a : κ) : later.LeadsBy initial step (pick a) := by
    let i := pick a
    have low : (B.test i).workingAnchor - Q.backstep < time i - step := by
      rw [← (B.test i).geometry_backstep]
      exact lt_of_lt_of_le (by linarith [early i, strip i]) (start i)
    have ready (t : ℝ) (next : X.start i ≤ t) := live i (X.point i).re (early i) a.property t (by rwa [← strip i])
    exact ⟨low, ready _ (start i), ready _ ((start i).trans (sub_le_self _ step0)),
      X.slow.later start, fun _ left => X.real_room i _ ((start i).trans_lt left)⟩
  have atTarget (a : κ) : later.ServedWith initial lead (pick a) := by
    have ready : initial.Ready (B.test (pick a)).path (later.point (pick a)).re :=
      live (pick a) (X.point (pick a)).re (early (pick a)) a.property _ (sub_le_self _ span0)
    exact WindowFrameTrials.ServedWith.of_leads ready stepLead (leads a)
  obtain ⟨S, _, _, starts⟩ := serve κ pick atTarget
  obtain ⟨floorStart, commonFloorStart, readFloor⟩ :=
    exists_floor_of_ready_starts (fun a : κ => time (pick a)) S.free_log S.started shape
  obtain ⟨floorPoint, commonFloorPoint, floorWindow⟩ :=
    controlledFamily_ready_entering_window_of_explicit B shape explicit span0 commonFloorStart
  let readyType := {a : κ // floorPoint.Ready (B.test (pick a)).path (X.point (pick a)).re}
  let source (a : readyType) := pick a.val
  let result := S.reindex (Subtype.val : readyType → κ)
  have hasFloor : FloorAfterStarts result.actual := by
    intro a t past
    have low : (B.test (source a)).workingAnchor - Q.backstep < time (source a) := by
      rw [← (B.test (source a)).geometry_backstep]
      linarith [early (source a), strip (source a), start (source a)]
    have fit : (X.point (source a)).re - span ≤ time (source a) := by
      rw [← strip (source a)]
      exact (start (source a)).trans (sub_le_self _ step0)
    exact readFloor a.val low (floorWindow _ _ (early _) a.property _ fit) t past
  refine ⟨⟨gate.comparisons ++ floorPoint.comparisons⟩, common.append commonFloorPoint,
    readyType, source, result, hasFloor, fun a => starts step stepLead a.val (leads a.val), ?_⟩
  intro i h
  obtain ⟨chosen, floorReady⟩ := (RateThreshold.ready_append gate floorPoint).mp h
  exact ⟨⟨⟨i, chosen⟩, floorReady⟩, rfl⟩

/-- Serve the old answer at its longer cut, then read the same tests at
the shorter cut required by the trials of the solved chart. -/
theorem WindowServesRoomsAt.reading_frames_reserved {depth : RayDepth C} {reserve sideFloor : ℝ} (reserve0 : 0 ≤ reserve)
    (fitBack : W.Refines ((W.raiseSideWeight sideFloor).withBackstep (W.backstep + reserve) (le_add_of_nonneg_right reserve0)))
    (service : WindowServesRoomsAt C mark order power near depth jets
      ((W.raiseSideWeight sideFloor).withBackstep (W.backstep + reserve) (le_add_of_nonneg_right reserve0)) side lead)
    (weight : side ≤ Q.minimumSideWeight) (joins : ∀ j, 4 * Q.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j)
    (jet : jets ≤ Q.jetOrder) (taylor : jets ≤ Q.taylorOrder) (backstep : R.backstep ≤ W.backstep)
    (angular : B.InAngularRooms) (explicit : ∀ i, ExplicitPath (B.test i).path ((B.test i).workingAnchor - Q.backstep))
    (shape : LeftSlack.BlockShape F) (less : inner < power)
    (sidePowers : ∀ i, (B.test i).geometry.sidePower ≤ inner)
    (X : WindowFrameTrials C near' order B) (fit : X.box ⊆ near) (oldRoom : X.box ⊆ W.ordinary.larger)
    (step0 : 0 ≤ step) (stepLead : lead ≤ step)
    (start : ∀ i, X.start i = (X.point i).re - (step + reserve + 1))
    (before : ∀ i, (B.test i).geometry.commonStart + (step + reserve + 1) + 3 < (X.point i).re)
    (paths : ∀ i, (A.test i).path = (B.test i).path)
    (usable : ∀ i, X.point i ∈ usablePacketBand (A.test i) (X.sign i) (X.band i))
    (edge : ∀ i p,
      ((A.test i).geometry.room (X.sign i) p).good (X.point i).re -
        ((A.test i).geometry.room (X.sign i) p).collarWidth (X.point i).re =
      ((B.test i).geometry.room (X.sign i) p).good (X.point i).re -
        ((B.test i).geometry.room (X.sign i) p).collarWidth (X.point i).re) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∃ (κ : Type) (pick : κ → ι) (Y : WindowFrameTrials C near' order (A.reindex pick))
        (S : WindowFrameServing C mark power W Y)
        (Z : WindowFrameTrials C near' order (B.reindex pick))
        (long : WindowFrameServing C mark power
          ((W.raiseSideWeight sideFloor).withBackstep (W.backstep + reserve) (le_add_of_nonneg_right reserve0)) Z),
        FloorAfterStarts long.actual ∧ S.actual = long.actual.weaken fitBack rfl ∧
        (∀ a, Z.sign a = Y.sign a ∧ Z.band a = Y.band a ∧ Z.point a = Y.point a ∧ Z.input a = Y.input a) ∧
        Z.box = Y.box ∧
        (∀ a, (long.actual.test a).geometry.commonStart = (S.actual.test a).geometry.commonStart - reserve) ∧
        Y.box = X.box ∧ (∀ a, Y.input a = X.input (pick a)) ∧
        (∀ a, Y.sign a = X.sign (pick a) ∧ Y.band a = X.band (pick a) ∧ Y.point a = X.point (pick a)) ∧
        (∀ a, Y.tests.reference a = X.tests.reference (pick a)) ∧
        (∀ a, (S.actual.test a).geometry.commonStart =
          max ((A.test (pick a)).workingAnchor - R.backstep) ((X.point (pick a)).re - 1)) ∧
        ∀ i, gate.Ready (A.test i).path (X.point i).re → i ∈ range pick := by
  let time (i : ι) := max ((A.test i).workingAnchor - R.backstep) ((X.point i).re - 1)
  have past (i : ι) : time i < (X.point i).re :=
    max_lt ((A.test i).cut_lt_re_of_mem_room (usable i).1) (sub_lt_self _ one_pos)
  let earlier (i : ι) := time i - reserve
  have starts (i : ι) : X.start i ≤ earlier i - step := by
    have lower : (X.point i).re - 1 ≤ time i := le_max_right _ _
    linarith [start i]
  have early (i : ι) : earlier i < (X.point i).re := (sub_le_self _ reserve0).trans_lt (past i)
  have anchor (i : ι) : (B.test i).path.anchor - (W.backstep + reserve) ≤ earlier i := by
    rw [← paths i]
    have upper : (A.test i).path.anchor - W.backstep ≤ time i :=
      (sub_le_sub (A.test i).working_anchor_after_tuning backstep).trans (le_max_left _ _)
    change (A.test i).path.anchor - (W.backstep + reserve) ≤ time i - reserve
    linarith
  obtain ⟨gate, common, κ, pick, long, longFloor, begins, covers⟩ :=
    WindowServesRoomsAt.serve_atStarts service weight joins jet taylor angular explicit shape less
      sidePowers X fit oldRoom step0 stepLead (by positivity : 0 ≤ step + reserve + 1) start before earlier starts early anchor
  have clock (a : κ) : (long.actual.test a).workingAnchor - W.backstep = time (pick a) := by
    have h := (long.actual.test a).geometry_backstep
    rw [begins] at h
    change time (pick a) - reserve = (long.actual.test a).workingAnchor - (W.backstep + reserve) at h
    linarith
  let short := long.atRefinedCut fitBack rfl rfl rfl (fun a => (clock a).trans_lt (past (pick a)))
  have held (a : κ) : time (pick a) = (short.actual.test a).geometry.commonStart := (clock a).symm
  let later := short.later (time ∘ pick) (fun a => sub_le_self _ reserve0) (fun a => past (pick a)) (fun a => (held a).le)
  have after (a : κ) : ((A.reindex pick).test a).workingAnchor - R.backstep ≤ time (pick a) :=
    le_max_left _ _
  let Y := later
  let shortView := WindowFrameServing.reading _ (fun a => paths (pick a)) (fun a => usable (pick a)) after Y
    (fun a => edge (pick a))
  refine ⟨gate, common, κ, pick, _, shortView, _, long, longFloor, rfl, ?_, rfl, ?_, rfl, ?_,
    fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun a => clock a, ?_⟩
  · intro a
    refine ⟨rfl, rfl, rfl, ?_⟩
    change X.input (pick a) = Fin.append (X.tests.value (pick a) (X.point (pick a)))
      (fun l => Complex.exp ((A.test (pick a)).path.freeLog (X.point (pick a)) l))
    simp only [WindowFrameTrials.input, paths]
  · intro a
    change (long.actual.test a).geometry.commonStart = (short.actual.test a).geometry.commonStart - reserve
    rw [begins a, ← held a]
  · intro a
    exact WindowFrameTrials.reading_input _ (fun x => paths (pick x)) (fun x => usable (pick x)) after a
  · intro i ready
    exact covers i (by rwa [← paths i])

#print axioms WindowServesRoomsAt.serve_atStarts
#print axioms WindowServesRoomsAt.reading_frames_reserved

end Hilbert16.CleanRoom
