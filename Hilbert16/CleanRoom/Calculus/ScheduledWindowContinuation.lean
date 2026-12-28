import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedGoodSuccessor
import Hilbert16.CleanRoom.Calculus.AngularPrescribedWindowRays
import Hilbert16.CleanRoom.Calculus.AngularSelectedWindowAngles
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledCutoffSuccessors
import Hilbert16.CleanRoom.Calculus.ScheduledNestedWindow
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWindowAdvance
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
/-! # Cutoff continuation of a recorded schedule

The prescribed vector fixes the new rays. One delay serves every
previous family on those rays, retaining the earlier collars.
Source: `03-separation.tex:91–112,142–147,191–205,1335–1354`;
`04-calculus.tex:42–77,223–241,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- The selected working cut pays its lead with one displacement,
uniform in all numerical angle vectors and side floors. -/
def FixedWindowAdvance (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : ScheduledScalarData V.carrier C growth) (a : P.Answer) : Prop :=
  ∀ lead : ℝ, ∃ shift : ℝ, 0 ≤ shift ∧ (P.working a).backstep + lead ≤ shift ∧
    ∀ (angle : Fin m → ℝ), (∀ j, 0 < angle j) → (∀ j, angle j ≤ (P.admission a).maximumJoinEpsilon j) →
    ∀ power sideFloor : ℝ, 2 < power → power ≤ V.power →
    ∃ weight : ℝ, sideFloor ≤ weight ∧
      ScheduledCutoffSuccessors V near P D.pathSupply D.uniform_forward_anchors.rateConstant
        a angle shift weight power 0 0 (fun {R} S => D.uniform_forward_anchors.certified R S)
        (D.uniform_forward_anchors.certified (P.working a))

set_option maxHeartbeats 4500000 in
theorem ScheduledWindowRecording.fixedAdvance
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : ScheduledScalarData V.carrier C growth) (a : P.Answer)
    (word : [] ∈ (P.working a).derivatives)
    (room : RealNeighbourhood V.chart near) (regime : PacketRegimeWitness C)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    {depth : RayDepth V.chart} {jets : ℕ}
    (window : WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets (P.admission a))
    (register : ScheduledWindowRecording P near a (D.uniform_forward_anchors.certified (P.working a))) :
    FixedWindowAdvance V near D P a := by
  intro lead
  let W := P.admission a
  obtain ⟨history, history0, vectors⟩ :=
    raySamples_fixedHistory_of_localWindow V room regime backgrounds W W (PacketRequest.SameBeforeCeiling.refl W) window
  let shift := max (history + 2 * W.backstep + 3) ((P.working a).backstep + lead)
  have delay : history + 2 * W.backstep + 3 ≤ shift := le_max_left _ _
  have nonneg : 0 ≤ shift := by linarith [W.backstep_positive]
  refine ⟨shift, nonneg, le_max_right _ _, fun angle angle0 capped power sideFloor low high => ?_⟩
  obtain ⟨weight, side, serve⟩ := vectors angle sideFloor angle0 capped capped
  refine ⟨weight, side, ?_⟩
  intro R shorter old O box _ held tracked fits closed kept narrow margin powerOld clock
  obtain ⟨N, B, seed, geometry, nested, controls⟩ :=
    P.nestedWindow (E := fun i => (old.evaluation i).flag) a word tracked old.forward old.anchors_far
      held.lifts closed angle angle0 kept history0 low high narrow margin powerOld (serve shorter fits tracked)
  let tail := old.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)
  have tailHeld : WindowTrackedFamily V near growth tail.family tail.evaluation := held.reindex _
  have back : W.backstep - R.backstep ≤ shift := by linarith [R.backstep_positive, W.backstep_positive]
  obtain ⟨next, exact, successor, expressions, listed, phase, _, estimates, ready, path, evaluated, angles,
    rooms, rates, stored, charges⟩ := P.windowAdvance a _ register tail tailHeld geometry low high delay back
  exact ⟨N, next, exact, successor, fun i sign j => (rooms i sign j).trans (nested i sign j),
    fun e used => expressions e used, phase, estimates, ready clock, path, evaluated, rates,
    fun i => ⟨(angles i).1, (angles i).2.1.trans (controls i).2, (angles i).2.2.trans (controls i).1⟩,
    listed, next.bounds.sourcePrecision_positive.le, next.bounds.joinPrecision_positive.le, charges, stored⟩

set_option maxHeartbeats 4500000 in
theorem ScheduledWindowRecording.continuation
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : ScheduledScalarData V.carrier C growth) (a : P.Answer)
    (word : [] ∈ (P.working a).derivatives)
    (room : RealNeighbourhood V.chart near) (regime : PacketRegimeWitness C)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    {depth : RayDepth V.chart} {jets : ℕ}
    (window : WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets (P.admission a))
    (register : ScheduledWindowRecording P near a (D.uniform_forward_anchors.certified (P.working a))) :
    ScheduledCutoffContinuation V near D P a := by
  intro angle angle0 capped lead power sideFloor low high _
  obtain ⟨shift, shift0, later, vectors⟩ := ScheduledWindowRecording.fixedAdvance V near D P a word
    room regime backgrounds window register lead
  obtain ⟨weight, side, serve⟩ := vectors angle angle0 capped power sideFloor low high
  exact ⟨shift, weight, shift0, later, side, serve⟩

#print axioms ScheduledWindowRecording.fixedAdvance
#print axioms ScheduledWindowRecording.continuation

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
