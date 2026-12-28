import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ContinuationNewCertification
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveZeroGerms
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.PreparedRetainedRetarget
import Hilbert16.CleanRoom.Calculus.PreparedWindowAngularDatum
import Hilbert16.CleanRoom.Calculus.PreparedWindowDatum
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexInputPreparation
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexSupplyAssembly
import Hilbert16.CleanRoom.Tools.JointLawFrameContinuation
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawFrameLifts
import Hilbert16.CleanRoom.Tools.JointLawFrameReplyInputs
import Hilbert16.CleanRoom.Tools.JointLawUniformLeftSlack
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The prepared input on the actual bounded-window continuation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.FramePolynomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {P : OwnAnswers V growth}
  {service : RoomService V near} {regime : PacketRegimeWitness C} {within : P.FirstRoomsIn service}

local notation "WindowHistories" => (P.windowTrackedHistories service regime within)
local notation "SourceHistories" => (P.trackedHistories service regime within)

set_option maxHeartbeats 6000000 in
/-- The selected frame's preparation is ready on the same marked
continuation after changing its certification to bounded windows.
The finite working classes and their literal cuts are retained.
Source: `03-separation.tex:91–112,142–172,1211–1299`;
`04-calculus.tex:34–77,223–241,494–537,735–817`. -/
theorem windowHistories_nativeReadyContinuation
    (later : (WindowHistories).LaterFamilies) (targets : (WindowHistories).TargetFamilies)
    (probes : (WindowHistories).ProbesAndAims) (laterOld : (SourceHistories).LaterFamilies)
    (probesOld : (SourceHistories).ProbesAndAims)
    (order : ℕ) (coherence : PacketCoherence C order P.plan) (classes : P.ClassOrders service.ceiling)
    (orders : ∀ R, 10 ≤ (P.plan R).working.taylorOrder) (atMarks : ReadsAtMarks V.carrier V.mark C)
    (main : TerminalMarksFree C.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l))
    (positive : C.tree.array.IsPositive) :
    let D := (WindowHistories).datum regime later targets probes order coherence
    let preparation := framePreparation service regime within laterOld targets probesOld order coherence classes orders
      atMarks main backgrounds
    ∃ S : RoomComplexPathSupply C D,
      MarkedSamples V.mark S.rooms S.evaluations S.ready ∧ ForwardAnswers D S ∧
      PreparedRetainedReplyInputsInReservedClasses D S ∧
      ∀ R Q, preparation.ready R Q → S.ready R Q := by
  intro D preparation
  have controlled := frame_controlledReplies service regime within laterOld targets probesOld order coherence
    classes orders atMarks main backgrounds (uniformLeftSlack F b)
  have forward := frame_forwardReplies service regime within laterOld targets probesOld order coherence
    classes orders atMarks main backgrounds (uniformLeftSlack F b)
  have marked := frame_markedSamples service regime within laterOld targets probesOld order coherence
    classes orders atMarks main backgrounds
  let old := preparation.toRoomComplexPathSupply _ _ controlled (preparation.sampleLifts_of_marked _ _ marked)
  let production := (WindowHistories).production regime later targets probes
  let S : RoomComplexPathSupply C D := old.withAnchorProduction production rfl
  have preparedOld := frame_preparedRetainedReplyInputsInClasses service regime within laterOld targets probesOld order
    coherence classes orders atMarks main backgrounds (zeroGermsAgree_of_positive D positive) old (fun _ _ h => h)
  have prepared : PreparedRetainedReplyInputsInClasses D S :=
    PreparedRetainedReplyInputsWith.of_commonPlan preparedOld rfl rfl (fun _ _ h => h)
  have capped := PreparedRetainedReplyInputsInClasses.withReserveBound prepared 0 (fun Q => by
    change (0 : ℝ) ≤ max 0 0
    exact le_max_right _ _)
  have markedOld : MarkedSamples V.mark old.rooms old.evaluations old.ready := marked
  have markedS : MarkedSamples V.mark S.rooms S.evaluations S.ready :=
    MarkedSamples.withAnchorProduction (V := V) (S := old) markedOld production rfl
  exact ⟨S, markedS, forward, capped, fun _ _ h => h⟩

#print axioms windowHistories_nativeReadyContinuation

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
