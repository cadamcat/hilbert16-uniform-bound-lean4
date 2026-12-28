import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListCopies
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionCuts
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionData
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionReply
import Hilbert16.CleanRoom.Calculus.ScheduledGatherEntries
import Hilbert16.CleanRoom.Calculus.ScheduledGatherHeld
import Hilbert16.CleanRoom.Calculus.ScheduledInternalItems
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPreparedListRule
/-! # The entering prefixes used for internal word estimates

A list rule computes its items independently of the words.
Check the entering labels using the earlier words and retain
the same receipts for every finite derivative order. Repeated
occurrences give the union of their lists of demands.
Source: `03-separation.tex:132–147,191–205`,
`04-calculus.tex:34–77,141–158,245–306,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint JointGrowth JointGrowth.ReserveDraft

variable {m n k : ℕ} {b : Space n} {R Q W : PacketRequest m n k b}

theorem _root_.Hilbert16.Blueprint.HeldEntryPrefixes.sameItems (h : HeldEntryPrefixes R Q) (same : Q.SameItems W) :
    HeldEntryPrefixes R W := by
  intro j hj
  obtain ⟨labels, uses, transitions⟩ := h j hj
  refine ⟨?_, ?_, ?_⟩
  · rw [same.labels]
    exact labels
  · rw [same.domainUses]
    exact uses
  · rw [same.transitions]
    exact transitions

theorem _root_.Hilbert16.Blueprint.HeldEntryPrefixes.allCopies (O base : PacketRequest m n k b) (copies : List (PacketRequest m n k b))
    (h : ∀ I ∈ copies, HeldEntryPrefixes (O.withItems base) I) :
    HeldEntryPrefixes (O.withItems base) (allItems base copies) := by
  induction copies with
  | nil => exact fun _ _ => ⟨fun _ h fresh => (fresh h).elim, fun _ h fresh => (fresh h).elim,
      fun _ h fresh => (fresh h).elim⟩
  | cons I rest ih =>
    have joined := (ih (fun z hz => h z (List.mem_cons_of_mem _ hz))).joinInputs (h I List.mem_cons_self)
    exact fun j hj => joined j hj

#print axioms HeldEntryPrefixes.sameItems
#print axioms HeldEntryPrefixes.allCopies

end Hilbert16.CleanRoom.Series

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint ReserveDraft Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ} (rule : ListRule V Y G Z g)

theorem gatheredEntries
    (preserves : rule.KeepsHeld)
    (S : PreparedListAnswerData V Y G) (place : Fin w → Option (Fin v))
    (A : ScheduledLongAnswer S w) (P : Set (Fin w)) (R : ListRequest m n k w b)
    (on : (rule.extendScheduledData S place).On A P)
    (later : ∀ e ∈ P, LaterRequestExtension (((rule.extendScheduledData S place).working A).member e) (R.member e))
    (kept : ∀ e ∈ P, HeldItemsCovered (((rule.extendScheduledData S place).working A).member e) (R.member e))
    (entries : ∀ e ∈ P, HeldEntryPrefixes (((rule.extendScheduledData S place).working A).member e) (R.member e))
    (asks : ListRequest m n k v b)
    (items : ∀ x, asks.items x = gatherDemands ((S.working A.inner).items x)
      (fun e => rule.asked x (place e) (R.member e)) (rule.readersOf place P x))
    (x : Fin v) : HeldEntryPrefixes ((S.working A.inner).member x) (asks.member x) := by
  have hold := HeldEntryPrefixes.gatherInputs (S.working A.inner).controls ((S.working A.inner).items x)
    (fun e => rule.asked x (place e) (R.member e)) (rule.readersOf place P x)
  change HeldEntryPrefixes _ (asks.controls.withItems (asks.items x))
  rw [items]
  suffices hh : HeldEntryPrefixes ((S.working A.inner).member x)
      (gatherDemands ((S.working A.inner).items x)
        (fun e => rule.asked x (place e) (R.member e)) (rule.readersOf place P x)) from fun j hj => hh j hj
  refine hold ?_
  intro e he
  simp only [readersOf, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at he
  obtain ⟨present, o, at_x⟩ := he
  have paid := (on.2 e present).1
  have fitted := (on.2 e present).2.1
  rcases h : place e with _ | y
  · rw [h] at at_x paid fitted
    obtain rfl : rule.operand o = x := at_x
    have old := paid o
    let O := (S.working A.inner).controls
    let Q := priorWords (O.withItems (A.items e)) (R.member e)
    have use := preserves o O (A.items e) Q fitted.1 (priorWords_later (later e present))
      ((kept e present).priorWords (entries e present))
    have needed := use.entries.sameItems (rule.need_items _ (rule.next_items
      (priorWords_items (O.withItems (A.items e)) (R.member e))))
    have lowered : (O.withItems (rule.need (rule.operand o) (A.items e))).Refines
        ((S.working A.inner).member (rule.operand o)) :=
      ⟨old.1, subset_rfl, old.2.2.1, old.2.2.2.1, le_rfl, fun _ => le_rfl, old.2.2.2.2.2.2.1,
        old.2.2.2.2.2.2.2.1, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, old.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    exact needed.ofEarlier lowered rfl
  · rw [h] at at_x paid
    obtain rfl : y = x := at_x
    exact (entries e present).ofEarlier paid rfl

#print axioms gatheredEntries

end Hilbert16.CleanRoom.JointGrowth.ListRule
