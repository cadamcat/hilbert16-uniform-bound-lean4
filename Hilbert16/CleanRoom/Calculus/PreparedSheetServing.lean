import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.EnteringReadyWindows
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.ReadingWindowFrames
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.RequestRooms.AngularRooms
/-! # Serving the primary sheet trials on a prepared interval

The strips extend to the earlier cut. The ordinary sheet reply
starts inside the reading interval and uses the preceding part of
the strips for its lead and the readiness at that start.
Source: `03-separation.tex:91–147`;
`04-calculus.tex:34–77,795–855,889–939`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {near near' : Set (ComplexSpace n)} {order jets : ℕ}
  {n₀ : ℕ} {b₀ : Space n₀} {R Q : PacketRequest m n₀ k b₀} {ι : Type}
  {A : ControlledPacketTests F b₀ R ι} {B : ControlledPacketTests F b₀ Q ι}
  {W : PacketRequest m n k b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
  {power side inner lead step : ℝ}

/-- The prepared strip yields an actual ordinary reply at each
numerically ready target of the reading interval. -/
theorem WindowServesRoomsAt.reading_frames_atDistance {depth : RayDepth C}
    (service : WindowServesRoomsAt C mark order power near depth jets W side lead)
    (weight : side ≤ Q.minimumSideWeight) (joins : ∀ j, 4 * Q.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j)
    (jet : jets ≤ Q.jetOrder) (taylor : jets ≤ Q.taylorOrder) (backstep : R.backstep ≤ W.backstep)
    (angular : B.InAngularRooms) (explicit : ∀ i, ExplicitPath (B.test i).path ((B.test i).workingAnchor - Q.backstep))
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts B) (less : inner < power)
    (sidePowers : ∀ i, (B.test i).geometry.sidePower ≤ inner)
    (X : WindowFrameTrials C near' order B) (fit : X.box ⊆ near) (oldRoom : X.box ⊆ W.ordinary.larger)
    (step0 : 0 ≤ step) (stepLead : lead ≤ step)
    {lag : ℝ} (lag0 : 0 < lag)
    (start : ∀ i, X.start i = (X.point i).re - (step + lag))
    (before : ∀ i, (B.test i).geometry.commonStart + (step + lag) + 3 < (X.point i).re)
    (paths : ∀ i, (A.test i).path = (B.test i).path)
    (usable : ∀ i, X.point i ∈ usablePacketBand (A.test i) (X.sign i) (X.band i))
    (edge : ∀ i p,
      ((A.test i).geometry.room (X.sign i) p).good (X.point i).re -
        ((A.test i).geometry.room (X.sign i) p).collarWidth (X.point i).re =
      ((B.test i).geometry.room (X.sign i) p).good (X.point i).re -
        ((B.test i).geometry.room (X.sign i) p).collarWidth (X.point i).re) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∃ (κ : Type) (pick : κ → ι) (Y : WindowFrameTrials C near' order (A.reindex pick))
        (S : WindowFrameServing C mark power W Y),
        Y.box = X.box ∧ (∀ a, Y.input a = X.input (pick a)) ∧
        (∀ a, Y.sign a = X.sign (pick a) ∧ Y.band a = X.band (pick a) ∧ Y.point a = X.point (pick a)) ∧
        (∀ a, Y.tests.reference a = X.tests.reference (pick a)) ∧
        (∀ a, (S.actual.test a).geometry.commonStart =
          max ((A.test (pick a)).workingAnchor - R.backstep) ((X.point (pick a)).re - lag)) ∧
        ∀ i, gate.Ready (A.test i).path (X.point i).re → i ∈ range pick := by
  let time (i : ι) := max ((A.test i).workingAnchor - R.backstep) ((X.point i).re - lag)
  have oldStart (i : ι) : X.start i ≤ time i := by
    rw [start]
    exact (by linarith : (X.point i).re - (step + lag) ≤ (X.point i).re - lag).trans (le_max_right _ _)
  have lateStart (i : ι) : time i < (X.point i).re :=
    max_lt ((A.test i).cut_lt_re_of_mem_room (usable i).1) (sub_lt_self _ lag0)
  let Y := X.later time oldStart lateStart
  have lower (i : ι) : X.start i ≤ time i - step := by
    rw [start]
    have := le_max_right ((A.test i).workingAnchor - R.backstep) ((X.point i).re - lag)
    change (X.point i).re - lag ≤ time i at this
    linarith
  have anchor (i : ι) : (B.test i).path.anchor - W.backstep ≤ Y.start i := by
    change (B.test i).path.anchor - W.backstep ≤ time i
    rw [← paths i]
    exact (sub_le_sub (A.test i).working_anchor_after_tuning backstep).trans (le_max_left _ _)
  obtain ⟨initial, commonInitial, _, _, serve⟩ :=
    service B weight joins jet taylor angular explicit inner less sidePowers Y fit oldRoom anchor
  obtain ⟨gate, commonGate, live⟩ :=
    controlledFamily_ready_entering_window B shape floor (show 0 ≤ step + lag by linarith) commonInitial
  let κ := {i : ι // gate.Ready (B.test i).path (X.point i).re}
  let pick : κ → ι := Subtype.val
  have leads (a : κ) : Y.LeadsBy initial step (pick a) := by
    let i := pick a
    have low : (B.test i).workingAnchor - Q.backstep < time i - step := by
      rw [← (B.test i).geometry_backstep]
      exact lt_of_lt_of_le (by linarith [before i, start i]) (lower i)
    have range (t : ℝ) (past : X.start i ≤ t) := live i (X.point i).re (before i) a.property t (by linarith [start i, past])
    exact ⟨low, range _ (lower i), range _ ((lower i).trans (sub_le_self _ step0)),
      X.slow.later lower, fun _ past => X.real_room i _ ((lower i).trans_lt past)⟩
  have served (a : κ) : Y.ServedWith initial lead (pick a) := by
    have ready : initial.Ready (B.test (pick a)).path (Y.point (pick a)).re := by
      change initial.Ready (B.test (pick a)).path (X.point (pick a)).re
      exact live (pick a) (X.point (pick a)).re (before (pick a)) a.property _
        (sub_le_self _ (by linarith))
    exact WindowFrameTrials.ServedWith.of_leads ready stepLead (leads a)
  obtain ⟨S, _, _, startAt⟩ := serve κ pick served
  have after (a : κ) : ((A.reindex pick).test a).workingAnchor - R.backstep ≤ (Y.reindex pick).start a := by
    change (A.test (pick a)).workingAnchor - R.backstep ≤ time (pick a)
    exact le_max_left _ _
  let Y' := (Y.reindex pick).reading (fun a => paths (pick a)) (fun a => usable (pick a)) after
  let S' := WindowFrameServing.reading (Y.reindex pick) (fun a => paths (pick a))
    (fun a => usable (pick a)) after S (fun a => edge (pick a))
  refine ⟨gate, commonGate, κ, pick, Y', S', rfl, ?_, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, ?_, ?_⟩
  · intro a
    exact WindowFrameTrials.reading_input (Y.reindex pick) (fun x => paths (pick x)) (fun x => usable (pick x)) after a
  · exact fun a => startAt step stepLead a (leads a)
  · intro i ready
    exact ⟨⟨i, by rwa [paths i] at ready⟩, rfl⟩

/-- The prepared strip yields an actual ordinary reply at each
numerically ready target of the reading interval. -/
theorem WindowServesRoomsAt.reading_frames {depth : RayDepth C}
    (service : WindowServesRoomsAt C mark order power near depth jets W side lead)
    (weight : side ≤ Q.minimumSideWeight) (joins : ∀ j, 4 * Q.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j)
    (jet : jets ≤ Q.jetOrder) (taylor : jets ≤ Q.taylorOrder) (backstep : R.backstep ≤ W.backstep)
    (angular : B.InAngularRooms) (explicit : ∀ i, ExplicitPath (B.test i).path ((B.test i).workingAnchor - Q.backstep))
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts B) (less : inner < power)
    (sidePowers : ∀ i, (B.test i).geometry.sidePower ≤ inner)
    (X : WindowFrameTrials C near' order B) (fit : X.box ⊆ near) (oldRoom : X.box ⊆ W.ordinary.larger)
    (step0 : 0 ≤ step) (stepLead : lead ≤ step)
    (start : ∀ i, X.start i = (X.point i).re - (step + 1))
    (before : ∀ i, (B.test i).geometry.commonStart + (step + 1) + 3 < (X.point i).re)
    (paths : ∀ i, (A.test i).path = (B.test i).path)
    (usable : ∀ i, X.point i ∈ usablePacketBand (A.test i) (X.sign i) (X.band i))
    (edge : ∀ i p,
      ((A.test i).geometry.room (X.sign i) p).good (X.point i).re -
        ((A.test i).geometry.room (X.sign i) p).collarWidth (X.point i).re =
      ((B.test i).geometry.room (X.sign i) p).good (X.point i).re -
        ((B.test i).geometry.room (X.sign i) p).collarWidth (X.point i).re) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∃ (κ : Type) (pick : κ → ι) (Y : WindowFrameTrials C near' order (A.reindex pick))
        (S : WindowFrameServing C mark power W Y),
        Y.box = X.box ∧ (∀ a, Y.input a = X.input (pick a)) ∧
        (∀ a, Y.sign a = X.sign (pick a) ∧ Y.band a = X.band (pick a) ∧ Y.point a = X.point (pick a)) ∧
        (∀ a, Y.tests.reference a = X.tests.reference (pick a)) ∧
        (∀ a, (S.actual.test a).geometry.commonStart =
          max ((A.test (pick a)).workingAnchor - R.backstep) ((X.point (pick a)).re - 1)) ∧
        ∀ i, gate.Ready (A.test i).path (X.point i).re → i ∈ range pick := WindowServesRoomsAt.reading_frames_atDistance service weight joins jet taylor backstep angular explicit shape floor less
    sidePowers X fit oldRoom step0 stepLead one_pos start before paths usable edge

/-- The selected angular trials can start far enough before their
target to pay the physical lead of the cleaned estimates. -/
theorem WindowServesRoomsAt.reading_frames_with_lead {depth : RayDepth C}
    (service : WindowServesRoomsAt C mark order power near depth jets W side lead)
    (weight : side ≤ Q.minimumSideWeight) (joins : ∀ j, 4 * Q.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j)
    (jet : jets ≤ Q.jetOrder) (taylor : jets ≤ Q.taylorOrder) (backstep : Q.backstep ≤ W.backstep)
    (angular : B.InAngularRooms) (explicit : ∀ i, ExplicitPath (B.test i).path ((B.test i).workingAnchor - Q.backstep))
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts B) (less : inner < power)
    (sidePowers : ∀ i, (B.test i).geometry.sidePower ≤ inner)
    (X : WindowFrameTrials C near' order B) (fit : X.box ⊆ near) (oldRoom : X.box ⊆ W.ordinary.larger)
    (step0 : 0 ≤ step) (stepLead : lead ≤ step) {lag cleanedLead : ℝ} (lag0 : 0 < lag) (leadFit : cleanedLead < lag)
    (start : ∀ i, X.start i = (X.point i).re - (step + lag))
    (before : ∀ i, (B.test i).geometry.commonStart + (step + lag) + 3 < (X.point i).re) :
    ∃ gate : RateThreshold m, CommonFar B gate ∧
      ∃ (κ : Type) (pick : κ → ι) (Y : WindowFrameTrials C near' order (B.reindex pick))
        (S : WindowFrameServing C mark power W Y),
        Y.box = X.box ∧ (∀ a, Y.input a = X.input (pick a)) ∧
        (∀ a, Y.sign a = X.sign (pick a) ∧ Y.band a = X.band (pick a) ∧ Y.point a = X.point (pick a)) ∧
        (∀ a, Y.tests.reference a = X.tests.reference (pick a)) ∧
        (∀ a, (S.actual.test a).workingAnchor - W.backstep + cleanedLead < (Y.point a).re) ∧
        ∀ i, gate.Ready (B.test i).path (X.point i).re → i ∈ range pick := by
  obtain ⟨gate, common, κ, pick, Y, S, sameBox, input, place, reference, starts, covers⟩ :=
    WindowServesRoomsAt.reading_frames_atDistance service weight joins jet taylor backstep angular explicit shape floor less
      sidePowers X fit oldRoom step0 stepLead lag0 start before (fun _ => rfl) X.usable (fun _ _ => rfl)
  refine ⟨gate, common, κ, pick, Y, S, sameBox, input, place, reference, ?_, covers⟩
  intro a
  have earlier : (B.test (pick a)).workingAnchor - Q.backstep ≤ (X.point (pick a)).re - lag := by
    rw [← (B.test (pick a)).geometry_backstep]
    linarith [before (pick a)]
  rw [← (S.actual.test a).geometry_backstep, starts, max_eq_right earlier, (place a).2.2]
  linarith

#print axioms WindowServesRoomsAt.reading_frames_with_lead
#print axioms WindowServesRoomsAt.reading_frames_atDistance
#print axioms WindowServesRoomsAt.reading_frames

end Hilbert16.CleanRoom
