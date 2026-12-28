import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedWindowReadyContinuation
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexInputPreparation
import Hilbert16.CleanRoom.Tools.JointLawFrameContinuation
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawFrameReplyInputs
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.PlannedOutput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The initial marked frame supplies the half-angle preparation

The frame's answer, its own working request and its chosen input
each have a positive allowance on the fixed finite class. Use the
minimum of the three before selecting the retained angles.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,223–241,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}
  {P : OwnAnswers V growth} (S : RoomService V near) (regime : PacketRegimeWitness C)
  (within : P.FirstRoomsIn S) (later : (P.trackedHistories S regime within).LaterFamilies)
  (targets : (P.trackedHistories S regime within).TargetFamilies)
  (probes : (P.trackedHistories S regime within).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
  (classes : P.ClassOrders S.ceiling)
  (orders : ∀ R, 10 ≤ (P.plan R).working.taylorOrder) (atMarks : ReadsAtMarks V.carrier V.mark C)
  (main : TerminalMarksFree C.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l))

include classes in
theorem scheduledPlanClasses (plan : D.plan = P.plan) (unreserved : ∀ R, D.familyReserve R = 0) :
    ScheduledPlanClasses D := by
  intro R
  refine ⟨0, P.floor R, P.floor_positive R, fun Q same => ?_⟩
  rw [plan, unreserved]
  refine ⟨plan_sameBeforeCeiling S classes same, le_max_right _ _, fun j held below =>
    le_antisymm ((P.paid Q).refines.2.2.2.2.2.1 j) (P.keeps Q j held ?_)⟩
  rwa [P.floor_same R Q same]

set_option maxHeartbeats 3200000 in
theorem scheduledHalfInputs (paths : RoomComplexPathSupply C D)
    (ready : ∀ R Q,
      (framePreparation S regime within later targets probes order coherence classes orders atMarks main backgrounds).ready
        R Q → paths.ready R Q) :
    ScheduledHalfInputs paths := by
  let input R := replyInput S regime within later targets probes order coherence classes orders atMarks main backgrounds R 0
  intro R
  let cap (j : Fin m) := min (P.floor R j) (min (P.floor (P.plan R).working j) (P.floor (input R) j))
  refine ⟨input R, cap, fun j => lt_min (P.floor_positive _ _)
    (lt_min (P.floor_positive _ _) (P.floor_positive _ _)), fun Q same small => ?_⟩
  have shape : (input R).SameBeforeCeiling (input Q) :=
    replyInput_sameBeforeCeiling S regime within later targets probes order coherence classes orders atMarks main backgrounds
      same 0 0
  have paid : Q.Refines (input Q) :=
    (frameDemand_offers S regime within later targets probes order coherence classes orders atMarks main backgrounds
      Q).1.refines.trans (PacketRequest.growthExtension_raiseSideWeight _ _).refines
  have offered := replyInput_ready S regime within later targets probes order coherence classes orders atMarks main backgrounds Q 0
  refine ⟨input Q, ready _ _ offered, shape, paid, fun j held => ?_⟩
  obtain ⟨fst, snd⟩ := le_min_iff.mp (small j held)
  obtain ⟨middle, last⟩ := le_min_iff.mp snd
  rw [← P.floor_same R Q same] at fst
  rw [← P.floor_same _ _ (plan_sameBeforeCeiling S classes same)] at middle
  rw [← P.floor_same _ _ shape] at last
  have exactAngle : (P.plan (input Q)).working.maximumJoinEpsilon j = Q.maximumJoinEpsilon j / 2 :=
    replyInput_retained_angle_eq_half S regime within later targets probes order coherence classes orders atMarks
      main backgrounds Q 0 j held fst middle last
  exact (le_antisymm (P.keeps (input Q) j (paid.2.1 held) ((paid.2.2.2.2.2.1 j).trans last))
    ((P.paid (input Q)).refines.2.2.2.2.2.1 j)).trans exactAngle

#print axioms scheduledPlanClasses
#print axioms scheduledHalfInputs

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
