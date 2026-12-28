import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedListLaterOnCoveredRoom
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledHeldItems
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Retest.FormalArray
/-! # Capped later answers with paid derivative words -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- Select a later answer at the same finite class, carrying a receipt
on that actual answer. -/
def PreparedListAnswerData.SelectsLaterWithReceipt
    (A : PreparedListAnswerData V L G) (a : A.Answer) (part : Set (Fin v))
    (R : ListRequest m n k v b) (cap : Fin m → ℝ) (receipt : A.Answer → Prop) : Prop :=
  ∀ Q : ListRequest m n k v b, Q.items = R.items → R.controls.SameExceptAngles Q.controls →
    (∀ j, Q.controls.maximumJoinEpsilon j ≤ cap j) →
    (∀ e ∈ part, LaterRequestExtension ((A.working a).member e) (Q.member e)) →
    (∀ e ∈ part, HeldDemandsKept ((A.working a).member e) (Q.member e)) →
    ∃ next, LaterAnswerSelected A a part Q next ∧ receipt next

/-- Cap the new angles of a later request while preserving the finite
class and the receipt on the selected successor.
Source: `03-separation.tex:133–147,191–205`; `04-calculus.tex:34–77`. -/
theorem PreparedListAnswerData.laterCappedWithReceipt
    (A : PreparedListAnswerData V L G) (a : A.Answer) (part : Set (Fin v)) (R : ListRequest m n k v b)
    (some : part.Nonempty) {receipt : A.Answer → Prop}
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (select : A.SelectsLaterWithReceipt a part R cap receipt)
    (held : ∀ j ∈ (A.working a).controls.retainedJoins, R.controls.maximumJoinEpsilon j ≤ cap j)
    (later : ∀ e ∈ part, LaterRequestExtension ((A.working a).member e) (R.member e))
    (words : ∀ e ∈ part, HeldDemandsKept ((A.working a).member e) (R.member e)) :
    ∃ next, LaterAnswerSelected A a part R next ∧
      (∀ j, (A.working next).controls.maximumJoinEpsilon j ≤ cap j) ∧ receipt next := by
  let Q : ListRequest m n k v b := ⟨R.controls.lowerAngles cap positive, R.items⟩
  have small := R.controls.lowerAngles_below cap positive
  have laterQ (e : Fin v) (he : e ∈ part) : LaterRequestExtension ((A.working a).member e) (Q.member e) := by
    have ext := later e he
    refine ⟨ext.1.trans ((R.member e).pays_lowerAngles cap positive).refines, ?_, ext.2.2⟩
    exact fun j hj => le_min (ext.2.1 j hj) ((ext.2.1 j hj).trans (held j hj))
  obtain ⟨next, ⟨onNext, paid, joins, keep⟩, keptReceipt⟩ :=
    select Q rfl (R.controls.sameExceptAngles_lowerAngles cap positive) small laterQ
      (fun e he => (words e he).withItems Q.controls)
  obtain ⟨e, he⟩ := some
  refine ⟨next, ⟨onNext, fun x hx => ⟨((R.member x).pays_lowerAngles cap positive).trans (paid x hx).1,
    (paid x hx).2⟩, joins, ?_⟩, ?_, keptReceipt⟩
  · exact fun fits bg => keep fits bg
  · intro j
    exact ((paid e he).1.refines.2.2.2.2.2.1 j).trans (small j)

/-- Cap the new angles of a later request with the announced
demands of every held join. -/
theorem ScheduledPreparedListAnswers.laterCapped
    (S : ScheduledPreparedListAnswers V L G) (a : S.Answer) (part : Set (Fin v)) (R : ListRequest m n k v b)
    (some : part.Nonempty) (on : S.On a part)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (held : ∀ j ∈ (S.working a).controls.retainedJoins, R.controls.maximumJoinEpsilon j ≤ cap j)
    (later : ∀ e ∈ part, LaterRequestExtension ((S.working a).member e) (R.member e))
    (words : ∀ e ∈ part, HeldDemandsKept ((S.working a).member e) (R.member e)) :
    ∃ next, LaterAnswerSelected S.toPreparedListAnswerData a part R next ∧
      ∀ j, (S.working next).controls.maximumJoinEpsilon j ≤ cap j := by
  obtain ⟨next, selected, caps, _⟩ :=
    S.toPreparedListAnswerData.laterCappedWithReceipt a part R some (receipt := fun _ => True) cap positive
      (fun Q _ _ _ advance paid => by
        obtain ⟨next, chosen⟩ := S.later a part Q some on advance paid
        exact ⟨next, chosen, trivial⟩) held later words
  exact ⟨next, selected, caps⟩

/-- An admitted later request at the kept angles can be answered on
the caller's covered ordinary room. Changing the room keeps the same
demand restrictions at each retained join.
Source: `03-separation.tex:133–147,191–205`; `04-calculus.tex:34–77,227–231`. -/
theorem ScheduledPreparedListAnswers.laterCappedOnCoveredRoom
    (S : ScheduledPreparedListAnswers V L G) (a : S.Answer) (part : Set (Fin v))
    (nonempty : part.Nonempty) (on : S.On a part)
    (parent : OrdinaryRoom n b) (parentCovered : parent.larger ⊆ (S.working a).controls.ordinary.larger)
    (R : ListRequest m n k v b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (held : ∀ j ∈ (S.working a).controls.retainedJoins, R.controls.maximumJoinEpsilon j ≤ cap j)
    (later : ∀ e ∈ part, LaterRequestExtension (((S.working a).member e).withRoom parent) (R.member e))
    (words : ∀ e ∈ part, HeldDemandsKept (((S.working a).member e).withRoom parent) (R.member e))
    (fits : ∀ e ∈ part, OrdinaryRoomFits (L e).core
      (((S.working a).member e).withRoom R.controls.ordinary) (R.member e))
    (background : ∀ e ∈ part, BackgroundRoomFits (L e).core
      (((S.working a).member e).withRoom R.controls.ordinary) (R.member e)) :
    ∃ next, S.On next part ∧ (S.working next).controls.ordinary.larger = R.controls.ordinary.larger ∧
      (S.working next).controls.retainedJoins = R.controls.retainedJoins ∧
      (∀ j, (S.working next).controls.maximumJoinEpsilon j ≤ cap j) ∧
      ∀ e ∈ part,
        PaysFiniteRequest (R.member e) (((S.working next).member e).withRoom R.controls.ordinary) ∧
        LaterRequestExtension (((S.working a).member e).withRoom parent)
          (((S.working next).member e).withRoom R.controls.ordinary) ∧
        OrdinaryRoomFits (L e).core (((S.working a).member e).withRoom R.controls.ordinary)
          (((S.working next).member e).withRoom R.controls.ordinary) := by
  apply selectLaterOnCoveredRoom S.working S.On a part nonempty parent parentCovered R later fits
    (fun next => ∀ j, (S.working next).controls.maximumJoinEpsilon j ≤ cap j)
  intro Q oldLater
  obtain ⟨next, selected, caps⟩ := S.laterCapped a part Q nonempty on cap positive held oldLater
    (fun e he => ⟨(words e he).words,
      ⟨(words e he).items.labels, (words e he).items.uses, (words e he).items.normalizations,
        (words e he).items.transitions, (words e he).items.earlierTransitions⟩,
      fun j hj => (words e he).entries j hj⟩)
  obtain ⟨onNext, paid, joins, room⟩ := selected
  refine ⟨next, onNext, paid, joins, fun fit => room fit ?_, caps⟩
  intro e he l sign α last fresh
  exact (closure_mono inter_subset_left).trans (background e he l sign α last fresh)

#print axioms ScheduledPreparedListAnswers.laterCapped
#print axioms PreparedListAnswerData.laterCappedWithReceipt
#print axioms ScheduledPreparedListAnswers.laterCappedOnCoveredRoom

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
