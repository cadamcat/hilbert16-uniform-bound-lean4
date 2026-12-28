import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionCuts
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionData
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionReply
import Hilbert16.CleanRoom.Calculus.ScheduledGatherHeld
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPreparedListRule
/-! # The item part of an internal estimate on a finite list

The input words used in a Taylor estimate may be longer than the
output words. A list rule computes its items independently of these
words. To check the items, first use the words previously announced
for the output and then transfer the resulting item inclusion.
The selected path still uses the original word guard.
Source: `03-separation.tex:132–147,191–205`,
`04-calculus.tex:34–77,223–241,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n} {R Q W : PacketRequest m n k b}

def priorWords (R Q : PacketRequest m n k b) : PacketRequest m n k b :=
  { Q with derivatives := R.derivatives, derivatives_sublist := R.derivatives_sublist }

theorem priorWords_items (R Q : PacketRequest m n k b) : (priorWords R Q).SameItems Q :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem priorWords_later (later : LaterRequestExtension R Q) :
    LaterRequestExtension R (priorWords R Q) :=
  ⟨⟨later.1.1, later.1.2.1, Finset.Subset.rfl, later.1.2.2.2⟩, later.2⟩

theorem _root_.Hilbert16.Blueprint.HeldItemsCovered.priorWords (h : HeldItemsCovered R Q) (entries : HeldEntryPrefixes R Q) :
    HeldDemandsKept R (ReserveDraft.priorWords R Q) :=
  ⟨fun _ => Finset.Subset.rfl, ⟨h.labels, h.uses, h.normalizations, h.transitions, h.earlierTransitions⟩,
    fun j hj => entries j hj⟩

theorem _root_.Hilbert16.Blueprint.HeldItemsCovered.sameItems (h : HeldItemsCovered R Q) (same : Q.SameItems W) :
    HeldItemsCovered R W := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [same.labels]
    exact h.labels
  · rw [same.domainUses]
    exact h.uses
  · rw [same.normalizations]
    exact h.normalizations
  · rw [same.transitions]
    exact h.transitions
  · rw [same.transitions]
    exact h.earlierTransitions

theorem _root_.Hilbert16.Blueprint.HeldItemsCovered.reitem (controls : PacketRequest m n k b) (h : HeldItemsCovered R Q) :
    HeldItemsCovered R (controls.withItems Q) :=
  ⟨h.labels, h.uses, h.normalizations, h.transitions, h.earlierTransitions⟩

theorem _root_.Hilbert16.Blueprint.HeldItemsCovered.gatherInputs {α : Type} (controls base : PacketRequest m n k b)
    (need : α → PacketRequest m n k b) (readers : List α)
    (paid : ∀ i ∈ readers, HeldItemsCovered (controls.withItems base) (need i)) :
    HeldItemsCovered (controls.withItems base) (gatherDemands base need readers) := by
  induction readers with
  | nil => exact ⟨fun _ _ _ h _ => h, fun _ _ _ h _ => h, fun _ _ _ h => Or.inl h,
    fun _ _ _ h _ fresh => (fresh h).elim, fun _ _ _ h _ => h⟩
  | cons i rest ih =>
    exact (paid i List.mem_cons_self).joinInputs (ih fun j hj => paid j (List.mem_cons_of_mem _ hj))

#print axioms priorWords_later
#print axioms HeldItemsCovered.gatherInputs

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint ReserveDraft

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}
  (rule : ListRule V Y G Z g)

theorem heldInputs (preserves : rule.KeepsHeld)
    (o : rule.Slot) (O R Q : PacketRequest m n k b)
    (closed : rule.Closed R ∧ R.retainedJoins = O.retainedJoins ∧ ListsFixedZeros Z.core R)
    (later : LaterRequestExtension (O.withItems R) Q) (held : HeldItemsCovered (O.withItems R) Q)
    (entries : HeldEntryPrefixes (O.withItems R) Q) :
    HeldItemsCovered (O.withItems (rule.need (rule.operand o) R)) (rule.need (rule.operand o) (rule.next Q)) :=
  (preserves o O R (priorWords (O.withItems R) Q) closed (priorWords_later later) (held.priorWords entries)).items.sameItems
    (rule.need_items _ (rule.next_items (priorWords_items _ _)))

theorem gatheredInputs (preserves : rule.KeepsHeld)
    (S : PreparedListAnswerData V Y G) (place : Fin w → Option (Fin v))
    (A : ScheduledLongAnswer S w) (P : Set (Fin w)) (R : ListRequest m n k w b)
    (on : (rule.extendScheduledData S place).On A P)
    (later : ∀ e ∈ P, LaterRequestExtension (((rule.extendScheduledData S place).working A).member e) (R.member e))
    (kept : ∀ e ∈ P, HeldItemsCovered (((rule.extendScheduledData S place).working A).member e) (R.member e))
    (entries : ∀ e ∈ P, HeldEntryPrefixes (((rule.extendScheduledData S place).working A).member e) (R.member e))
    (asks : ListRequest m n k v b)
    (items : ∀ x, asks.items x = gatherDemands ((S.working A.inner).items x)
      (fun e => rule.asked x (place e) (R.member e)) (rule.readersOf place P x))
    (x : Fin v) : HeldItemsCovered ((S.working A.inner).member x) (asks.member x) := by
  have hold := HeldItemsCovered.gatherInputs (S.working A.inner).controls ((S.working A.inner).items x)
    (fun e => rule.asked x (place e) (R.member e)) (rule.readersOf place P x)
  change HeldItemsCovered _ (asks.controls.withItems (asks.items x))
  rw [items]
  refine HeldItemsCovered.reitem asks.controls (hold ?_)
  intro e he
  simp only [readersOf, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at he
  obtain ⟨present, o, at_x⟩ := he
  have paid := (on.2 e present).1
  have fitted := (on.2 e present).2.1
  rcases h : place e with _ | y
  · rw [h] at at_x paid fitted
    obtain rfl : rule.operand o = x := at_x
    have old := paid o
    have needed := rule.heldInputs preserves o (S.working A.inner).controls (A.items e) (R.member e) fitted.1
      (later e present) (kept e present) (entries e present)
    have lowered : ((S.working A.inner).controls.withItems (rule.need (rule.operand o) (A.items e))).Refines
        ((S.working A.inner).member (rule.operand o)) :=
      ⟨old.1, subset_rfl, old.2.2.1, old.2.2.2.1, le_rfl, fun _ => le_rfl, old.2.2.2.2.2.2.1,
        old.2.2.2.2.2.2.2.1, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, old.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    exact needed.ofEarlier lowered rfl
  · rw [h] at at_x paid
    obtain rfl : y = x := at_x
    exact (kept e present).ofEarlier paid rfl

#print axioms gatheredInputs

end Hilbert16.CleanRoom.JointGrowth.ListRule
