import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularCappedScalarLater
import Hilbert16.CleanRoom.Calculus.AngularPreparedNativeWindowDatum
import Hilbert16.CleanRoom.Calculus.AngularScheduledScalarSeed
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRebase
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledFixedWindowHistory
import Hilbert16.CleanRoom.Calculus.ScheduledNativeRegistration
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecording
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourceExtension
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRebaseOnPreparedReply
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.Separation.SuccessorFamilies
/-! # A capped native source at the initial scalar

The earlier datum may be chosen at the common cap of the finite
calculation. At every ordinary subroom it records the same tests and
marks as the selected answer, with both directions of comparison
names and all actual join contours.
Source: `03-separation.tex:91–112,142–147,191–205,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,505–537,662–673,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Cleanup
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {G : Fin 1 → PacketRequest m n k b → ℝ}

set_option maxHeartbeats 4600000 in
theorem PreparedListAnswers.exists_cappedContext
    (S : PreparedListAnswers V (fun _ : Fin 1 => FrameAtom.context C) G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q)
    (regime : PacketRegimeWitness C)
    (order : ℕ) (coherent : ∀ plan : ∀ R, PlannedPacketRequest C R, PacketCoherence C order plan)
    (service : RoomService V near)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ),
        WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) (below : ∀ j, cap j ≤ service.ceiling 0 j) :
    ∃ ctx : PacketData C, ctx.carrier = V.carrier ∧ ctx.coherenceOrder = order ∧
      ctx.uniform_forward_anchors.rateConstant = 2 ∧ CarriedHistories ctx ctx.availability ∧
      CertifiedFamilyRebaseDomains ctx.uniform_forward_anchors ∧
      ∀ area ⊆ near, S.answerData.SourcesAt shape 0 subset_rfl ctx area cap positive := by
  let old := S.scalar (X := V.carrier) shape rfl 0
  let P := old.withAngularCap (shape 0) (S.scalar_cutoffs shape 0) cap positive
  choose first base joins within ten using fun R : PacketRequest m n k b =>
    S.exists_finiteScalarSeed shape 0 R service.neighbourhood.opened service.neighbourhood.contains
  have paid (R : PacketRequest m n k b) : PaysFiniteRequest R (P.working (first R)) :=
    (base R).trans ((old.working (first R)).pays_lowerAngles cap positive)
  have small (a : P.Answer) : service.Below (P.admission a) :=
    ⟨max (P.admission a).jetOrder (P.admission a).taylorOrder, le_max_left _ _, le_max_right _ _,
      fun j => ((old.working a).lowerAngles_below cap positive j).trans (below j)⟩
  let frame := PreparedWindowWordFrame.ofScalarAnswers P (shape 0) first paid joins service regime
    within small window backgrounds ten order (coherent _)
  let B := S.answerData.cappedMember shape 0 subset_rfl cap positive
  refine ⟨frame.datum, rfl, rfl, frame.rateEq, frame.datumCarried rfl, ?_, ?_⟩
  · exact CertifiedFamilyRebaseDomains.of_rebaseWithRoomInclusions
      (P.windowHistories_rebase first paid joins service regime within small window backgrounds)
  intro area sub a _ Q
  have record : ScheduledWindowRecording B area a (frame.datum.uniform_forward_anchors.certified (B.working a)) :=
    frame.recordsChosen (B := B) sub a rfl
  obtain ⟨history, states, certified⟩ := record Q
  exact ⟨B.working a, Q.select history states, id, tendsto_id, certified, fun _ _ => le_rfl, rfl,
    fun e he => ⟨e, he, rfl⟩, fun e he => ⟨e, he, rfl⟩, fun i =>
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, le_rfl, le_rfl, (Q.tracked.lifts i).symm,
        le_rfl, rfl, fun _ _ _ _ => rfl⟩⟩

#print axioms PreparedListAnswers.exists_cappedContext

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
