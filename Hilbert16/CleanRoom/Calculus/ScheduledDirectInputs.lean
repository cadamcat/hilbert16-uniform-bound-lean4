import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledDirectHead
import Hilbert16.CleanRoom.Calculus.ScheduledDirectLifts
import Hilbert16.CleanRoom.Calculus.ScheduledDirectPlan
import Hilbert16.CleanRoom.Calculus.ScheduledDirectProduction
import Hilbert16.CleanRoom.Calculus.ScheduledDirectReady
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSupply
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledThinReply
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAdmittedMarkedHistories
import Hilbert16.CleanRoom.Tools.JointLawDepthPositive
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexInputPreparation
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexSupplyAssembly
import Hilbert16.CleanRoom.Tools.JointLawFrameContinuation
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOuterRoom
import Hilbert16.CleanRoom.Tools.JointLawServedLift
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.PlannedOutput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # The finite complex preparation of the native scalar

Take the maximum of the two jet bounds for depth and interpolation.
The two services use the very same marked frame and the input keeps
the half angles of the output. The backstep includes the full earlier
admission of the output before any samples are selected.
Source: `03-separation.tex:91–147,191–205,1211–1287,1335–1354`,
`04-calculus.tex:34–77,199–241,663–817,927–939,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.DirectWindowPlan

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {P : ScheduledScalarData V.carrier C growth}
  (B : DirectWindowPlan P near) (advance : DirectWindowState.Continues P near)
  (move : B.Rebases advance) (order : ℕ) (coherence : PacketCoherence C order B.firstPlan)

local notation "D" => B.datum advance move order coherence
local notation "U" => B.rooms advance move order coherence
local notation "Y" => B.accepts advance move order coherence

abbrev classOrder (R : PacketRequest m n k b) :=
  max (B.firstPlan R).working.jetOrder (B.firstPlan R).working.taylorOrder

theorem classOrder_eq {R Q : PacketRequest m n k b} (same : R.SameBeforeCeiling Q) :
    B.classOrder Q = B.classOrder R := by
  obtain ⟨_, _, _, select⟩ := B.stable R
  have models := (select Q same).1
  exact congrArg₂ max models.jetOrder models.taylorOrder

theorem depthRequest (R : PacketRequest m n k b) :
    ∃ W : PacketRequest m n k b, W.ordinary.larger ⊆ near ∧
      (innerRoom (B.firstPlan R).working.ordinary).larger ⊆ W.ordinary.smaller ∧
      ServesRoomsOwn V.chart V.mark V.order V.power near B.service.depth
        (B.service.jets (B.classOrder R)) W := by
  let O := innerRoom (B.firstPlan R).working.ordinary
  obtain ⟨room, small, within⟩ := exists_outerRoom O.larger_compact_closure O.larger_convex.closure
    (subset_closure (O.closure_inside (subset_closure O.contains_germ)))
    B.service.neighbourhood.opened ((innerRoom_box _).trans (B.within R))
  let W := (B.firstPlan R).working.withRoom room
  obtain ⟨_, _, _, angles⟩ := B.below (B.first R)
  exact ⟨W, within, subset_closure.trans small, (B.service.servesRoomsWith (B.classOrder R) W
    (le_max_left _ _) (le_max_right _ _) angles).self⟩

theorem servesAdmission (R : PacketRequest m n k b) :
    ServesRoomsOwn V.chart V.mark V.order V.power near B.service.depth
      (B.service.jets (B.classOrder R)) (P.admission (B.first R)) := by
  obtain ⟨_, _, _, angles⟩ := B.below (B.first R)
  exact (B.service.servesRoomsWith (B.classOrder R) (P.admission (B.first R))
    (le_max_left _ _) (le_max_right _ _) angles).self

set_option maxHeartbeats 5500000 in
theorem inputs (atMarks : ReadsAtMarks V.carrier V.mark C) (main : TerminalMarksFree C.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l)) :
    B.HasInputs advance move order coherence := by
  obtain ⟨interp, lift⟩ := B.lifts advance move order coherence atMarks main backgrounds
  obtain ⟨depth, deep⟩ := exists_depthPositiveWith B.service (depth := B.service.depth) B.regime
  choose ask within box served using B.depthRequest
  choose side time _ samples using fun R => lift R (B.servesAdmission R)
  choose c _ positive using fun R => deep (ask R) (served R) (within R)
  let jets R := max (max interp (2 * B.service.jets (B.classOrder R) + 2))
    (max (max depth (2 * B.service.jets (B.classOrder R) + 2)) 2)
  let back R := max (time R) (c R)
  let prep := DirectPreparation.preparation D jets side back
  have stable {R Q : PacketRequest m n k b} (same : R.SameBeforeCeiling Q) : jets Q = jets R := by
    unfold jets
    rw [B.classOrder_eq same]
  have marked : MarkedSamples V.mark (U) (Y) prep.ready := by
    intro R Q ready ι A E accepted _ room _ atoms large μ
    obtain ⟨first, paid, _⟩ := (prep.readiness ready).2
    obtain ⟨jet, taylor, weight, angles, clock, twelve, coh⟩ :=
      frameRaisedDemand_reads paid.refines (B.paid Q).refines
    exact samples R Q A E (first.trans (B.paid Q)) ((B.joins Q).trans (ready.2.trans (B.joins R).symm))
      ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor) weight angles
      ((le_max_left _ _).trans_lt clock) twelve coh accepted room atoms large μ
  have controlled : prep.ControlledReplies (U) (Y) := by
    intro R Q ready ι A seed _ room _
    obtain ⟨_, paid, inner⟩ := (prep.readiness ready).2
    obtain ⟨jet, taylor, _, _, clock, _⟩ := frameRaisedDemand_reads paid.refines (B.paid Q).refines
    have admission : FamilyAdmittedAt V.carrier A (B.reserve Q) := (U).family_of Q ι A room
    have carried := V.carrier_carries.mp admission.2.1
    have small : (B.firstPlan Q).working.ordinary.larger ⊆ (ask R).ordinary.smaller :=
      (refines_iff.mp (inner.trans (B.paid Q)).refines).1.larger.trans (box R)
    obtain ⟨Θ, common, late⟩ := positive R A ((le_max_right _ _).trans jet)
      ((le_max_right _ _).trans taylor) carried carried.tuned small
    obtain ⟨O, thin, active, result⟩ :=
      B.thinReply Q A seed admission ((le_max_right _ _).trans_lt clock) common late
    exact ⟨O, Or.inl thin, (U).selected_angular Q ι O.family active (fun i => (O.evaluation i).flag), result⟩
  let S := prep.toRoomComplexPathSupply (U) (Y) controlled (prep.sampleLifts_of_marked _ _ marked)
  exact ⟨S, marked, DirectPreparation.half side back (B.classes advance move order coherence) stable
    (fun _ _ h => h)⟩

#print axioms classOrder_eq
#print axioms depthRequest
#print axioms servesAdmission
#print axioms inputs

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.DirectWindowPlan
