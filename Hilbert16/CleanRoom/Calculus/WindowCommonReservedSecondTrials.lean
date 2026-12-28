import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.RepeatedWindowServing
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowDatumAdmissionPadded
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
/-! # The earlier admission of the second marked trial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {near near' : Set (ComplexSpace n)} {order jets : ℕ}
  {R : PacketRequest m n k b} {n₀ : ℕ} {b₀ : Space n₀} {R₀ : PacketRequest m n₀ k b₀}
  {ι : Type} {A : ControlledPacketTests F b₀ R₀ ι} {X : WindowFrameTrials C near' order A}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {firstPower power side lead step span : ℝ}

/-- The selected cleanup plan is served at its earlier request. Reading
it at the working request keeps the original trial inputs and leaves the
same lead `span` before every target.
Source: `04-calculus.tex:42–77,494–537,839–869`. -/
theorem WindowFrameServing.exists_second_trials_atCommonReserve (S : WindowFrameServing C mark firstPower R X)
    (D : PacketData Out) (Q : ChildCut m k b) {depth : RayDepth C}
    {padding : ℝ} (padding0 : 0 ≤ padding) (enough : Q.reserve ≤ padding)
    (service : WindowServesRoomsAt C mark order power near depth jets
      (Q.working.familyAdmission padding padding0) side lead)
    (weight : side ≤ R.minimumSideWeight)
    (joins : ∀ j, 4 * R.maximumJoinEpsilon j ≤ Q.working.maximumJoinEpsilon j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder)
    (backstep : R.backstep ≤ (Q.working.familyAdmission padding padding0).backstep)
    (explicit : ∀ i, ExplicitPath (S.actual.test i).path ((S.actual.test i).workingAnchor - R.backstep))
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts S.actual) {inner : ℝ} (less : inner < power)
    (powerAt : ∀ i, (S.actual.test i).geometry.sidePower ≤ inner)
    (box : X.box ⊆ near) (oldRoom : X.box ⊆ Q.working.ordinary.larger)
    (span0 : 0 < span) (step0 : 0 ≤ step) (stepLead : lead ≤ step)
    (earlier : ∀ i, (S.actual.test i).geometry.commonStart + (span + padding + step) + 3 < (X.point i).re)
    (carry : ∀ {κ : Type} (B : ControlledPacketTests F b
        (Q.working.familyAdmission (Q.reserve) (Q.nonnegative)) κ),
      ChartCarries C power B → D.carrier.Carries B) :
    ∃ gate : RateThreshold m, CommonFar S.actual gate ∧
      ∃ (κ : Type) (pick : κ → ι) (Y : WindowFrameTrials C near' order (S.actual.reindex pick))
        (reading : WindowFrameServing C mark power Q.working Y),
        Q.Admits D reading.actual ∧ FloorAfterStarts reading.actual ∧
        (∀ a, (reading.actual.test a).geometry.commonStart = (X.point (pick a)).re - span) ∧
        (∀ a, Y.input a = X.input (pick a)) ∧
        (∀ a, Y.sign a = X.sign (pick a) ∧ Y.band a = X.band (pick a) ∧ Y.point a = X.point (pick a)) ∧
        (∀ i, gate.Ready (S.actual.test i).path (X.point i).re → i ∈ Set.range pick) := by
  have longSpan : 0 < span + padding := add_pos_of_pos_of_nonneg span0 padding0
  obtain ⟨gate, common, κ, pick, Y, U, hasFloor, starts, inputs, points, cover⟩ :=
    S.exists_second_trials service weight joins jet taylor backstep explicit shape floor less powerAt box oldRoom
      longSpan step0 stepLead earlier
  have late (i : κ) : (U.actual.test i).workingAnchor - Q.working.backstep < (Y.point i).re := by
    have cut := (U.actual.test i).geometry_backstep
    have ready := starts i
    rw [(points i).2.2]
    change (U.actual.test i).geometry.commonStart = (U.actual.test i).workingAnchor -
      (Q.working.backstep + padding) at cut
    linarith
  have rules (i : κ) : ExplicitRulesTo ((S.actual.reindex pick).test i).path
      (((S.actual.reindex pick).test i).workingAnchor - R.backstep) := explicit (pick i)
  have carried := U.chartCarries rules fun a l => FreePath.monotoneOn_freeReferenceLog _ (rules a).tuned.follows l
  obtain ⟨reading, admitted, cut, paths, _⟩ :=
    U.exists_admittedReading_fromCommonReserve D Q padding0 enough late carried carry
  have keptFloor : FloorAfterStarts reading.actual := by
    intro i u after
    rw [paths i]
    apply hasFloor i u
    have start := cut i
    linarith
  refine ⟨gate, common, κ, pick, Y, reading, admitted, keptFloor, fun i => ?_, inputs, points, cover⟩
  rw [cut i, starts i]
  ring

#print axioms WindowFrameServing.exists_second_trials_atCommonReserve

end Hilbert16.CleanRoom
