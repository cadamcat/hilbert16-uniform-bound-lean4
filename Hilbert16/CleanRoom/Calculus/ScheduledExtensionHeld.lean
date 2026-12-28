import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionCuts
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionData
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionInitial
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionLater
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionReceipt
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionReply
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledGatherBackground
import Hilbert16.CleanRoom.Calculus.ScheduledGatherHeld
import Hilbert16.CleanRoom.Calculus.ScheduledLaterShape
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedLaterOnCoveredRoom
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedListRule
/-! # The announced controls of a later list reply

A later class has fixed non-angular controls and item lists. Its
gathered operand request therefore lies in a single earlier class.
Cap the new angles at that class's ceiling while retaining all
previous joins. Read the source bound on the actual chosen reply.
Source: `03-separation.tex:91–112,142–172,191–205`;
`04-calculus.tex:34–77,223–241,291–313,356–432,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}
  (rule : ListRule V Y G Z g) (S : PreparedListAnswerData V Y G) (place : Fin w → Option (Fin v))
  (A : ScheduledLongAnswer S w) (P : Set (Fin w)) (R : ListRequest m n k w b)

def earlierRequest : ListRequest m n k v b :=
  ⟨rule.laterOrders place (S.working A.inner).controls A.items P R, fun x =>
    gatherDemands ((S.working A.inner).items x) (fun e => rule.asked x (place e) (R.member e))
      (rule.readersOf place P x)⟩

theorem earlierRequest_items {Q : ListRequest m n k w b}
    (items : Q.items = R.items) (fixed : R.controls.SameExceptAngles Q.controls) :
    (rule.earlierRequest S place A P Q).items = (rule.earlierRequest S place A P R).items := by
  funext x
  refine gatherDemands_congr _ _ fun e _ X => ?_
  have same := memberExceptAngles fixed items e
  exact rule.asked_join_congr x (place e) same.toSameBeforeCeiling.sameItems.listItems same.derivatives X

set_option maxHeartbeats 3600000 in
theorem numericalHeld (injective : Function.Injective place) (numeric : rule.Numerical)
    (transfer : rule.TransfersControls S place) (preserves : rule.KeepsHeld) (background : rule.KeepsBackground)
    (nonempty : P.Nonempty) (on : (rule.extendScheduledData S place).On A P)
    (family : ScheduledFamilyBounds m) (old : ScheduledReplyControls V)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (covers : ∀ j ∈ (S.working A.inner).controls.retainedJoins,
      (S.working A.inner).controls.maximumJoinEpsilon j ≤ cap j)
    (service : S.SelectsLaterWithReceipt A.inner (rule.reads place P)
      (rule.earlierRequest S place A P R) cap
      (fun a => S.RepliesAtControls a (rule.reads place P) family old)) :
    ∃ controls : ScheduledReplyControls V, (rule.extendScheduledData S place).SelectsLaterWithReceipt A P R cap
      (fun next => (rule.extendScheduledData S place).RepliesAtControls next P family controls) := by
  obtain ⟨e, he⟩ := nonempty
  have someReaders : (rule.reads place P).Nonempty := ⟨_, mem_reads (rule := rule) he rfl rule.top⟩
  obtain ⟨controls, pay⟩ := transfer family old
  refine ⟨controls, ?_⟩
  intro Q items fixed _ extension held
  obtain ⟨a', I', on', own, paid, joins, room, read⟩ :=
    rule.extendedScheduledLater S place injective A.inner A.items P Q ⟨e, he⟩ on.1
      (fun i hi => (on.2 i hi).1) (fun i hi => (on.2 i hi).2.1) (fun i hi => (on.2 i hi).2.2)
      extension True (fun _ => background) (fun a => S.RepliesAtControls a (rule.reads place P) family old) fun asks list same _ _ _ later => by
        have eq : asks.items = (rule.earlierRequest S place A P R).items :=
          (show asks.items = (rule.earlierRequest S place A P Q).items from funext list).trans
            (rule.earlierRequest_items S place A P R items fixed)
        have before := (rule.laterOrders_same place (S.working A.inner).controls A.items P numeric fixed items).trans same
        have kept := rule.gatheredHeld preserves S place A P Q on extension held asks list
        have bound (j) (hj : j ∈ (S.working A.inner).controls.retainedJoins) :
            asks.controls.maximumJoinEpsilon j ≤ cap j :=
          ((later _ someReaders.choose_spec).1.2.2.2.2.2.1 j).trans (covers j hj)
        obtain ⟨a', result, _, answer⟩ :=
          S.laterCappedWithReceipt A.inner (rule.reads place P) asks someReaders cap positive
            (receipt := fun a => S.RepliesAtControls a (rule.reads place P) family old)
            (fun W sameW sameC => service W (sameW.trans eq) (before.trans sameC))
            bound later (fun x _ => kept x)
        exact ⟨a', result.1, result.2.1, result.2.2.1, fun fit bg => result.2.2.2 fit (bg trivial), answer⟩
  exact ⟨⟨a', I'⟩, ⟨⟨on', own⟩, paid, joins, fun fit bg => room fit (fun _ => bg)⟩, pay _ P read⟩

#print axioms earlierRequest_items
#print axioms numericalHeld

end Hilbert16.CleanRoom.JointGrowth.ListRule
