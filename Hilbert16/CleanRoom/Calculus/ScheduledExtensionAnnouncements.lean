import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionCuts
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionData
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionHeld
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionInitial
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionLater
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionReceipt
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionReply
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledGatherBackground
import Hilbert16.CleanRoom.Calculus.ScheduledGatherHeld
import Hilbert16.CleanRoom.Calculus.ScheduledLaterShape
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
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
/-! # All three announcements for a scheduled list extension

The activated occurrences determine the operand list. In the case
without any retained join, fill the inactive slots with their template
items before computing the uniform bound. They are never evaluated.
Source: `03-separation.tex:91–112,142–172,191–205`;
`04-calculus.tex:34–77,223–241,291–313,356–432,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}
  (rule : ListRule V Y G Z g) (S : ScheduledPreparedListAnswers V Y G) (place : Fin w → Option (Fin v))

set_option maxHeartbeats 4500000 in
theorem scheduledAnnouncements (injective : Function.Injective place) (numeric : rule.Numerical)
    (transfer : rule.TransfersControls S.toPreparedListAnswerData place)
    (preserves : rule.KeepsHeld) (background : rule.KeepsBackground) (announced : S.AnnouncesControls) :
    (rule.extendScheduled S place injective preserves background).AnnouncesControls where
  initial := rule.numericalInitial S.toPreparedListAnswerData place numeric transfer announced.initial
  held A P R some on family := by
    obtain ⟨e, he⟩ := some
    have readers : (rule.reads place P).Nonempty := ⟨_, mem_reads (rule := rule) he rfl rule.top⟩
    obtain ⟨old, cap, positive, covers, service⟩ :=
      announced.held A.inner (rule.reads place P)
        (rule.earlierRequest S.toPreparedListAnswerData place A P R) readers on.1 family
    obtain ⟨controls, serve⟩ :=
      rule.numericalHeld S.toPreparedListAnswerData place A P R injective numeric transfer preserves background
        ⟨e, he⟩ on family old cap positive covers service
    exact ⟨controls, cap, positive, covers, serve⟩
  joinless A P some on free R T family := by
    obtain ⟨e, he⟩ := some
    let B := S.toPreparedListAnswerData
    have readers : (rule.reads place P).Nonempty := ⟨_, mem_reads (rule := rule) he rfl rule.top⟩
    let template := rule.earlierRequest B place A P R
    obtain ⟨bound, old, service⟩ :=
      announced.joinless A.inner (rule.reads place P) readers on.1 free template (T + w * T) family
    obtain ⟨controls, pay⟩ := transfer family old
    refine ⟨bound, controls, ?_⟩
    intro W fixed items jet taylor advance
    let Q : ListRequest m n k w b := ⟨W.controls, R.items⟩
    have sameMember (i : Fin w) (hi : i ∈ P) : W.member i = Q.member i :=
      congrArg (fun I => W.controls.withItems I) (items i hi)
    have extension (i) (hi : i ∈ P) : LaterRequestExtension
        ((S.working A.inner).controls.withItems (A.items i)) (Q.member i) := by
      rw [← sameMember i hi]
      exact advance i hi
    have orders := max_le jet taylor
    have total := Nat.add_le_add orders (Nat.mul_le_mul_left w orders)
    obtain ⟨a', I', on', own, paid, joins, room, jet', taylor', read⟩ :=
      rule.extendedScheduledLater B place injective A.inner A.items P Q ⟨e, he⟩ on.1
        (fun i hi => (on.2 i hi).1) (fun i hi => (on.2 i hi).2.1) (fun i hi => (on.2 i hi).2.2)
        extension True (fun _ => background) (fun a => (B.working a).controls.jetOrder ≤ bound ∧
          (B.working a).controls.taylorOrder ≤ bound ∧ B.RepliesAtControls a (rule.reads place P) family old)
        fun asks list same _ jets taylors later => by
          have eq : asks.items = template.items :=
            (show asks.items = (rule.earlierRequest B place A P Q).items from funext list).trans
              (rule.earlierRequest_items B place A P R (Q := Q) rfl fixed)
          have before := (rule.laterOrders_same place (S.working A.inner).controls A.items P
            (Q := Q) (R := R) numeric fixed rfl).trans same
          obtain ⟨a', result, bounds⟩ := service asks before (fun i _ => congrFun eq i)
            (jets.trans total) (taylors.trans total) later
          exact ⟨a', result.1, result.2.1, result.2.2.1, fun fit bg => result.2.2.2 fit (bg trivial), bounds⟩
    refine ⟨⟨a', I'⟩, ⟨⟨on', own⟩, ?_, joins, ?_⟩, jet', taylor', pay _ P read⟩
    · intro i hi
      rw [sameMember i hi]
      exact paid i hi
    · intro fits bg
      exact room (fun i hi => by rw [← sameMember i hi]; exact fits i hi)
        (fun _ i hi => by rw [← sameMember i hi]; exact bg i hi)

#print axioms scheduledAnnouncements

end Hilbert16.CleanRoom.JointGrowth.ListRule
