import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.AffineSourceTransitions
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Retest.FormalArray
/-! # Transport of selected preparation across a common plan -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D D' : PacketData C}
  {S : RoomComplexPathSupply C D} {S' : RoomComplexPathSupply C D'}

/-- The prepared inputs use the plan, the label growth prices, and readiness. Consequently
a change of certified families can reuse them when it preserves those data.
Source: `03-separation.tex:91–147`; `04-calculus.tex:34–77,223–241,494–537`. -/
theorem PreparedRetainedReplyInputsWith.of_commonPlan
    {Key : Type} {region : Key → Set (ComplexSpace n)} {fits : Key → PacketRequest m n k b → PacketRequest m n k b → Prop}
    (prepared : PreparedRetainedReplyInputsWith D S region fits)
    (plan : D'.plan = D.plan)
    (growth : D'.uniform_forward_anchors.growthBound = D.uniform_forward_anchors.growthBound)
    (ready : ∀ R Q, S.ready R Q → S'.ready R Q) :
    PreparedRetainedReplyInputsWith D' S' region fits := by
  intro R germ gaps asked J E room opened contains
  obtain ⟨J', enough, prepare⟩ := prepared R germ gaps asked J E room opened contains
  refine ⟨J', enough, fun words keeps uses jets taylor => ?_⟩
  obtain ⟨room', bound, openRoom', germRoom', numbers⟩ := prepare words keeps uses jets taylor
  refine ⟨room', bound, openRoom', germRoom', fun lower => ?_⟩
  obtain ⟨ceiling, positive, inputs⟩ := numbers lower
  refine ⟨ceiling, positive, fun request before below cut angle gap η angle0 gap0 η0 terms => ?_⟩
  obtain ⟨demand, Q, roomQ, paid, equal⟩ :=
    inputs request before below cut angle gap η angle0 gap0 η0 terms
  refine ⟨demand, Q, ?_, ?_, ?_⟩
  · rw [plan]
    exact roomQ
  · unfold ReplyInputsAt at paid ⊢
    simp only [plan, growth]
    exact ⟨paid.1, ready demand Q paid.2.1, paid.2.2⟩
  · rw [plan]
    exact equal

/-- Transport a fit that depends only on the working request. -/
theorem PreparedRetainedReplyInputsWith.of_commonPlan_unary
    {Key : Type} {region : Key → Set (ComplexSpace n)} {fits : Key → PacketRequest m n k b → Prop}
    (prepared : PreparedRetainedReplyInputsWith D S region (fun key _ working => fits key working))
    (plan : D'.plan = D.plan)
    (growth : D'.uniform_forward_anchors.growthBound = D.uniform_forward_anchors.growthBound)
    (ready : ∀ R Q, S.ready R Q → S'.ready R Q) :
    PreparedRetainedReplyInputsWith D' S' region (fun key _ working => fits key working) :=
  prepared.of_commonPlan (fits := fun key _ working => fits key working) plan growth ready

theorem PreparedRetainedReplyInputsByClass.of_commonPlan
    (prepared : PreparedRetainedReplyInputsByClass D S)
    (plan : D'.plan = D.plan)
    (growth : D'.uniform_forward_anchors.growthBound = D.uniform_forward_anchors.growthBound)
    (ready : ∀ R Q, S.ready R Q → S'.ready R Q) :
    PreparedRetainedReplyInputsByClass D' S' :=
  PreparedRetainedReplyInputsWith.of_commonPlan prepared plan growth ready

#print axioms PreparedRetainedReplyInputsWith.of_commonPlan
#print axioms PreparedRetainedReplyInputsWith.of_commonPlan_unary
#print axioms PreparedRetainedReplyInputsByClass.of_commonPlan

end Hilbert16.CleanRoom
