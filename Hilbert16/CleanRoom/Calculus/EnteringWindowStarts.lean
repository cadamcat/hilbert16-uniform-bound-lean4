import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.EnteringReadyWindows
import Hilbert16.CleanRoom.Calculus.EnteringServedTrials
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.RequestRooms.AngularRooms
/-! # Exact starts for entering trials on the original anchor windows

The old chart serves the trials with the prescribed earlier starts.
A common rate-gap threshold makes the requested lead available and
pays the consecutive floor of the new paths from those starts.
Source: `02-flags.tex:288–336,389–419`;
`03-separation.tex:91–112,149–172`; `04-calculus.tex:46–77,101–127`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁} {W : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b₁ R ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power side lead : ℝ} {near near' : Set (ComplexSpace n)}
  {order jets : ℕ}

/-- Arrange the exact starts and the consecutive floor on the selected
family. The anchored slow controls are read from a fixed step earlier. -/
theorem WindowFrameTrials.entering_frames_using
    (X : WindowFrameTrials C near' order A) (shape : LeftSlack.BlockShape F)
    (readiness : ∀ {H : RateThreshold m} (span : ℝ), 0 ≤ span → CommonFar A H →
      ∃ gate : RateThreshold m, CommonFar A gate ∧
        ∀ i v, (A.test i).geometry.commonStart + span + 3 < v →
          gate.Ready (A.test i).path v → ∀ t, v - span ≤ t → H.Ready (A.test i).path t)
    (service : ∃ far : RateThreshold m, CommonFar A far ∧
      ∀ (κ : Type) (index : κ → ι), (∀ a, X.ServedWith far lead (index a)) →
        ∃ S : WindowFrameServing C mark power W (X.reindex index),
          (∀ a, (S.actual.test a).path.start ≤ (A.test (index a)).path.start) ∧
          ∀ step : ℝ, lead ≤ step → ∀ a, X.LeadsBy far step (index a) →
            (S.actual.test a).geometry.commonStart = X.start (index a))
    {span step : ℝ} (span0 : 0 ≤ span) (step0 : 0 ≤ step) (stepLead : lead ≤ step)
    (start : ∀ i, X.start i = (X.point i).re - span)
    (slow : X.tests.SlowAbout (fun i => (A.test i).path.anchor) (fun i => X.start i - step))
    (real : ∀ i t, X.start i - step < t → freePathInput (A.test i).path (X.tests.reference i) t ∈ C.realDomain) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∃ (κ : Type) (pick : κ → ι) (S : WindowFrameServing C mark power W (X.reindex pick)),
        FloorAfterStarts S.actual ∧
        (∀ a, (S.actual.test a).geometry.commonStart = X.start (pick a)) ∧
        (∀ a, (S.actual.test a).path.start ≤ (A.test (pick a)).path.start) ∧
        ∀ i, (A.test i).geometry.commonStart + (span + step) + 3 < (X.point i).re →
          gate.Ready (A.test i).path (X.point i).re → i ∈ Set.range pick := by
  obtain ⟨initial, commonInitial, serve⟩ := service
  obtain ⟨pre, commonPre, atWindow⟩ :=
    readiness (span + step) (add_nonneg span0 step0) commonInitial
  let covered (H : RateThreshold m) (i : ι) : Prop :=
    (A.test i).geometry.commonStart + (span + step) + 3 < (X.point i).re ∧
      H.Ready (A.test i).path (X.point i).re
  let κ₀ := {i : ι // covered pre i}
  have lower (i : κ₀) : (A.test i.val).workingAnchor - R.backstep < X.start i.val - step := by
    rw [← (A.test i.val).geometry_backstep, start]
    linarith [i.property.1]
  have leads (i : κ₀) : X.LeadsBy initial step i.val := by
    refine ⟨lower i, atWindow _ _ i.property.1 i.property.2 _ ?_,
      atWindow _ _ i.property.1 i.property.2 _ ?_, slow, real i.val⟩
    · rw [start]
      linarith
    · rw [start]
      linarith
  have served (i : κ₀) : X.ServedWith initial lead i.val :=
    WindowFrameTrials.ServedWith.of_leads (atWindow _ _ i.property.1 i.property.2 _ (by linarith)) stepLead (leads i)
  obtain ⟨S, pathStart, startAt⟩ := serve κ₀ Subtype.val served
  obtain ⟨floorStart, commonFloorStart, readFloor⟩ :=
    exists_floor_of_ready_starts (fun i : κ₀ => X.start i.val) S.free_log S.started shape
  obtain ⟨atPoint, commonAtPoint, floorWindow⟩ :=
    readiness span span0 commonFloorStart
  let gate : RateThreshold m := ⟨pre.comparisons ++ atPoint.comparisons⟩
  let κ := {i : κ₀ // atPoint.Ready (A.test i.val).path (X.point i.val).re}
  let pick (i : κ) := i.val.val
  let old := S.reindex (Subtype.val : κ → κ₀)
  have floorOld : FloorAfterStarts old.actual := by
    intro a t past
    have cut := (lower a.val).trans_le (sub_le_self _ step0)
    have clock : (A.test a.val.val).geometry.commonStart + span + 3 < (X.point a.val.val).re :=
      lt_of_le_of_lt (by linarith) a.val.property.1
    exact readFloor a.val cut (floorWindow _ _ clock a.property _ (by rw [start])) t past
  refine ⟨gate, commonPre.append commonAtPoint, κ, pick, old, floorOld,
    fun a => startAt step stepLead a.val (leads a.val), fun a => pathStart a.val, ?_⟩
  intro i past ready
  obtain ⟨before, pointReady⟩ := (RateThreshold.ready_append pre atPoint).mp ready
  exact ⟨⟨⟨i, past, before⟩, pointReady⟩, rfl⟩

theorem WindowFrameTrials.entering_frames_of_service
    (X : WindowFrameTrials C near' order A) (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts A)
    (service : ∃ far : RateThreshold m, CommonFar A far ∧
      ∀ (κ : Type) (index : κ → ι), (∀ a, X.ServedWith far lead (index a)) →
        ∃ S : WindowFrameServing C mark power W (X.reindex index),
          (∀ a, (S.actual.test a).path.start ≤ (A.test (index a)).path.start) ∧
          ∀ step : ℝ, lead ≤ step → ∀ a, X.LeadsBy far step (index a) →
            (S.actual.test a).geometry.commonStart = X.start (index a))
    {span step : ℝ} (span0 : 0 ≤ span) (step0 : 0 ≤ step) (stepLead : lead ≤ step)
    (start : ∀ i, X.start i = (X.point i).re - span)
    (slow : X.tests.SlowAbout (fun i => (A.test i).path.anchor) (fun i => X.start i - step))
    (real : ∀ i t, X.start i - step < t → freePathInput (A.test i).path (X.tests.reference i) t ∈ C.realDomain) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∃ (κ : Type) (pick : κ → ι) (S : WindowFrameServing C mark power W (X.reindex pick)),
        FloorAfterStarts S.actual ∧
        (∀ a, (S.actual.test a).geometry.commonStart = X.start (pick a)) ∧
        (∀ a, (S.actual.test a).path.start ≤ (A.test (pick a)).path.start) ∧
        ∀ i, (A.test i).geometry.commonStart + (span + step) + 3 < (X.point i).re →
          gate.Ready (A.test i).path (X.point i).re → i ∈ Set.range pick
  := X.entering_frames_using shape
    (fun _ span0 common => controlledFamily_ready_entering_window A shape floor span0 common)
    service span0 step0 stepLead start slow real

/-- Arrange the exact starts and the consecutive floor on the selected
family. The anchored slow controls are read from a fixed step earlier. -/
theorem JointGrowth.WindowServesStartsAt.entering_frames
    (service : JointGrowth.WindowServesStartsAt C mark order power near jets W side lead)
    (weight : side ≤ R.minimumSideWeight) (joins : ∀ j, 4 * R.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder) (backstep : R.backstep < W.backstep)
    (rooms : A.InAngularRooms) (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts A) {inner : ℝ} (power' : inner < power)
    (sidePowers : ∀ i, (A.test i).geometry.sidePower ≤ inner)
    (X : WindowFrameTrials C near' order A) (fit : X.box ⊆ near) (oldRoom : X.box ⊆ W.ordinary.larger)
    {span step : ℝ} (span0 : 0 ≤ span) (step0 : 0 ≤ step) (stepLead : lead ≤ step)
    (start : ∀ i, X.start i = (X.point i).re - span)
    (slow : X.tests.SlowAbout (fun i => (A.test i).path.anchor) (fun i => X.start i - step))
    (real : ∀ i t, X.start i - step < t → freePathInput (A.test i).path (X.tests.reference i) t ∈ C.realDomain) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∃ (κ : Type) (pick : κ → ι) (S : WindowFrameServing C mark power W (X.reindex pick)),
        FloorAfterStarts S.actual ∧
        (∀ a, (S.actual.test a).geometry.commonStart = X.start (pick a)) ∧
        (∀ a, (S.actual.test a).path.start ≤ (A.test (pick a)).path.start) ∧
        ∀ i, (A.test i).geometry.commonStart + (span + step) + 3 < (X.point i).re →
          gate.Ready (A.test i).path (X.point i).re → i ∈ Set.range pick :=
  X.entering_frames_of_service shape floor
    (service A weight joins jet taylor backstep rooms explicit inner power' sidePowers X fit oldRoom)
    span0 step0 stepLead start slow real

/-- Serve a paired trial from an earlier explicit reference. -/
theorem JointGrowth.WindowServesStartsAt.entering_frames_explicit
    (service : JointGrowth.WindowServesStartsAt C mark order power near jets W side lead)
    (weight : side ≤ R.minimumSideWeight) (joins : ∀ j, 4 * R.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder) (backstep : R.backstep < W.backstep)
    (rooms : A.InAngularRooms) (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (shape : LeftSlack.BlockShape F) {inner : ℝ} (power' : inner < power)
    (sidePowers : ∀ i, (A.test i).geometry.sidePower ≤ inner)
    (X : WindowFrameTrials C near' order A) (fit : X.box ⊆ near) (oldRoom : X.box ⊆ W.ordinary.larger)
    {span step : ℝ} (span0 : 0 ≤ span) (step0 : 0 ≤ step) (stepLead : lead ≤ step)
    (start : ∀ i, X.start i = (X.point i).re - span)
    (slow : X.tests.SlowAbout (fun i => (A.test i).path.anchor) (fun i => X.start i - step))
    (real : ∀ i t, X.start i - step < t → freePathInput (A.test i).path (X.tests.reference i) t ∈ C.realDomain) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∃ (κ : Type) (pick : κ → ι) (S : WindowFrameServing C mark power W (X.reindex pick)),
        FloorAfterStarts S.actual ∧
        (∀ a, (S.actual.test a).geometry.commonStart = X.start (pick a)) ∧
        (∀ a, (S.actual.test a).path.start ≤ (A.test (pick a)).path.start) ∧
        ∀ i, (A.test i).geometry.commonStart + (span + step) + 3 < (X.point i).re →
          gate.Ready (A.test i).path (X.point i).re → i ∈ Set.range pick :=
  X.entering_frames_using shape
    (fun _ span0 common => controlledFamily_ready_entering_window_of_explicit A shape explicit span0 common)
    (service A weight joins jet taylor backstep rooms explicit inner power' sidePowers X fit oldRoom)
    span0 step0 stepLead start slow real

/-- Arrange the exact starts and the consecutive floor on the selected
family. The anchored slow controls are read from a fixed step earlier. -/
theorem JointGrowth.WindowServesRoomsAt.entering_frames_atAnchor {depth : RayDepth C}
    (service : JointGrowth.WindowServesRoomsAt C mark order power near depth jets W side lead)
    (weight : side ≤ R.minimumSideWeight) (joins : ∀ j, 4 * R.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder)
    (rooms : A.InAngularRooms) (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts A) {inner : ℝ} (power' : inner < power)
    (sidePowers : ∀ i, (A.test i).geometry.sidePower ≤ inner)
    (X : WindowFrameTrials C near' order A) (fit : X.box ⊆ near) (oldRoom : X.box ⊆ W.ordinary.larger)
    (anchor : ∀ i, (A.test i).path.anchor - W.backstep ≤ X.start i)
    {span step : ℝ} (span0 : 0 ≤ span) (step0 : 0 ≤ step) (stepLead : lead ≤ step)
    (start : ∀ i, X.start i = (X.point i).re - span)
    (slow : X.tests.SlowAbout (fun i => (A.test i).path.anchor) (fun i => X.start i - step))
    (real : ∀ i t, X.start i - step < t → freePathInput (A.test i).path (X.tests.reference i) t ∈ C.realDomain) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∃ (κ : Type) (pick : κ → ι) (S : WindowFrameServing C mark power W (X.reindex pick)),
        FloorAfterStarts S.actual ∧
        (∀ a, (S.actual.test a).geometry.commonStart = X.start (pick a)) ∧
        (∀ a, (S.actual.test a).path.start ≤ (A.test (pick a)).path.start) ∧
        ∀ i, (A.test i).geometry.commonStart + (span + step) + 3 < (X.point i).re →
          gate.Ready (A.test i).path (X.point i).re → i ∈ Set.range pick := by
  obtain ⟨initial, common, _, _, serve⟩ :=
    service A weight joins jet taylor rooms explicit inner power' sidePowers X fit oldRoom anchor
  refine X.entering_frames_of_service shape floor ⟨initial, common, ?_⟩ span0 step0 stepLead start slow real
  intro κ pick ready
  obtain ⟨S, _, early, starts⟩ := serve κ pick ready
  exact ⟨S, early, starts⟩

/-- Serve a paired trial with room bounds from an earlier explicit reference. -/
theorem JointGrowth.WindowServesRoomsAt.entering_frames_atAnchor_explicit {depth : RayDepth C}
    (service : JointGrowth.WindowServesRoomsAt C mark order power near depth jets W side lead)
    (weight : side ≤ R.minimumSideWeight) (joins : ∀ j, 4 * R.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder)
    (rooms : A.InAngularRooms) (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (shape : LeftSlack.BlockShape F) {inner : ℝ} (power' : inner < power)
    (sidePowers : ∀ i, (A.test i).geometry.sidePower ≤ inner)
    (X : WindowFrameTrials C near' order A) (fit : X.box ⊆ near) (oldRoom : X.box ⊆ W.ordinary.larger)
    (anchor : ∀ i, (A.test i).path.anchor - W.backstep ≤ X.start i)
    {span step : ℝ} (span0 : 0 ≤ span) (step0 : 0 ≤ step) (stepLead : lead ≤ step)
    (start : ∀ i, X.start i = (X.point i).re - span)
    (slow : X.tests.SlowAbout (fun i => (A.test i).path.anchor) (fun i => X.start i - step))
    (real : ∀ i t, X.start i - step < t → freePathInput (A.test i).path (X.tests.reference i) t ∈ C.realDomain) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∃ (κ : Type) (pick : κ → ι) (S : WindowFrameServing C mark power W (X.reindex pick)),
        FloorAfterStarts S.actual ∧
        (∀ a, (S.actual.test a).geometry.commonStart = X.start (pick a)) ∧
        (∀ a, (S.actual.test a).path.start ≤ (A.test (pick a)).path.start) ∧
        ∀ i, (A.test i).geometry.commonStart + (span + step) + 3 < (X.point i).re →
          gate.Ready (A.test i).path (X.point i).re → i ∈ Set.range pick := by
  obtain ⟨initial, common, _, _, serve⟩ :=
    service A weight joins jet taylor rooms explicit inner power' sidePowers X fit oldRoom anchor
  refine X.entering_frames_using shape
    (fun _ span0 common => controlledFamily_ready_entering_window_of_explicit A shape explicit span0 common)
    ⟨initial, common, ?_⟩ span0 step0 stepLead start slow real
  intro κ pick ready
  obtain ⟨S, _, early, starts⟩ := serve κ pick ready
  exact ⟨S, early, starts⟩

#print axioms JointGrowth.WindowServesRoomsAt.entering_frames_atAnchor
#print axioms JointGrowth.WindowServesStartsAt.entering_frames
#print axioms JointGrowth.WindowServesStartsAt.entering_frames_explicit
#print axioms JointGrowth.WindowServesRoomsAt.entering_frames_atAnchor_explicit

end Hilbert16.CleanRoom
