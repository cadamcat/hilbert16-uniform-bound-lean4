import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteFamilyTargets
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ResponseJoinCollars
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendMonomial
import Hilbert16.CleanRoom.Tools.JointLawCutoffCoverage
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawOperationResponse
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # The finite state of a retained selected packet response -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {fixedGrowth : PacketRequest m n k b → ℝ}

/-- A single actual reply on the chosen retained subrooms yields a
continuation of its packet. The new state uses its literal bounds, old
independent path and lifts, and the adjacent collar inclusions of the
tested subrooms.
Sources: 03-separation.tex:91–112,142–147,191–205,1211–1287;
04-calculus.tex:34–77,95–127,245–313. -/
theorem packetContinuedStateOnSelectedReply
    (P : PlannedPacketRequest K R) (retained : P.working.retainedJoins = R.retainedJoins)
    (old : PacketPathState K)
    (extension : LaterRequestExtension old.request P.working)
    (A B : ControlledPacketTests F b P.working Unit)
    (flags : PacketFlagEvaluation C (A.test ()))
    {seed : ∀ i, PacketFlagEvaluation K (B.test i)}
    (O : FlagPacketResponse B seed) (keeps : O.KeepsJoins)
    (path : SamePacketPath (old.family.test ()) (A.test ()))
    (anchor : (old.family.test ()).workingAnchor ≤ (A.test ()).workingAnchor)
    (mark : flags.lift = (old.evaluation ()).lift)
    (angles : ∀ j ∈ old.request.retainedJoins,
      (A.test ()).geometry.epsilon j = (old.family.test ()).geometry.epsilon j)
    (good : ∀ sign j, j ∈ old.request.retainedJoins → ∀ u, (A.test ()).geometry.commonStart < u →
      ((A.test ()).geometry.room sign j).good u = ((old.family.test ()).geometry.room sign j).good u)
    (continued : SamePacketPath (A.test ()) (B.test ()))
    (time : (B.test ()).workingAnchor = (A.test ()).workingAnchor)
    (seedLift : (seed ()).lift = flags.lift)
    (epsilon : ∀ j, (B.test ()).geometry.epsilon j = (A.test ()).geometry.epsilon j)
    (keptGood : ∀ sign j, ((B.test ()).geometry.room sign j).good = ((A.test ()).geometry.room sign j).good)
    (keptCollars : ∀ sign j, j ∈ old.request.retainedJoins →
      ((B.test ()).geometry.room sign j).collar ⊆ ((old.family.test ()).geometry.room sign j).collar)
    (growth : ∀ L, L.Refines P.working →
      PacketLabelGrowth O.family O.evaluation L (fixedGrowth L)) :
    let H : PacketPathState K := ⟨P.working, O.family, O.evaluation, O.bounds⟩
    PathContinuationBase old R H ∧ R.collarWindowConstant ≤ H.request.collarWindowConstant ∧
      (∀ sign j, j ∈ old.request.retainedJoins → j.val + 1 < m →
        ((H.family.test ()).geometry.room sign j).collar ⊆ ((old.family.test ()).geometry.room sign j).collar) ∧
      PolynomialStateOnContext H (A.test ()) flags.lift ∧
      ∀ L, L.Refines H.request → PacketLabelGrowth H.family H.evaluation L (fixedGrowth L) := by
  let H : PacketPathState K := ⟨P.working, O.family, O.evaluation, O.bounds⟩
  have later := Hilbert16.CleanRoom.FlagPacketResponse.workingAnchor_le_of_domain O ()
  have stateStart : (B.test ()).geometry.commonStart ≤ (H.family.test ()).geometry.commonStart := by
    rw [(B.test ()).geometry_backstep, (H.family.test ()).geometry_backstep]
    exact sub_le_sub_right later _
  have Bstart : (A.test ()).geometry.commonStart = (B.test ()).geometry.commonStart := by
    rw [(A.test ()).geometry_backstep, (B.test ()).geometry_backstep, time]
  have liftO : (H.evaluation ()).lift = (seed ()).lift :=
    funext fun sign => funext fun j => O.lifts () sign j
  have state : PolynomialStateOnContext H (B.test ()) (seed ()).lift := by
    refine ⟨O.same_inputs (), later, stateStart, liftO, keeps.1 (), ?_⟩
    intro sign j u past
    exact keeps.2 () sign j u ((H.family.test ()).geometry.common_start sign j ▸ past)
      ((B.test ()).geometry.common_start sign j ▸ stateStart.trans_lt past)
  have read := state.of_context_readback continued time.ge Bstart.le seedLift epsilon
    (fun sign j u _ => congrFun (keptGood sign j) u)
  have reached : PathContinuationBase old R H := by
    refine ⟨P.refines, extension, retained,
      concatenatePath path read.path, anchor.trans read.anchor, read.lifts.trans mark, ?_⟩
    intro sign j held
    refine ⟨(read.angles j).trans (angles j held), fun u after _ => ?_⟩
    have past : (H.family.test ()).geometry.commonStart < u :=
      (H.family.test ()).geometry.common_start sign j ▸ after
    exact (read.good sign j u past).trans (good sign j held u (read.start.trans_lt past))
  exact ⟨reached, P.collar_window,
    fun sign j held next => (Hilbert16.CleanRoom.FlagPacketResponse.joinCollar_subset O () sign j next
      (extension.1.2.1 held)).trans (keptCollars sign j held), read, growth⟩

#print axioms packetContinuedStateOnSelectedReply

end Hilbert16.CleanRoom.JointGrowth
