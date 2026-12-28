import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationLaterAsk
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
/-! # The finite order bound of a formation pullback -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {Z : FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {g : PacketRequest m n k b → ℝ}

/-- The pulled request retains the joins named by the output request. -/
theorem laterOperandRequest_joins (rule : ListRule V Y G Z g) (place : Fin w → Option (Fin v))
    (parent : ListRequest m n k v b) (selected : Set (Fin w)) (ask : ListRequest m n k w b)
    (room : OrdinaryRoom n b) :
    (rule.laterOperandRequest place parent selected ask room).controls.retainedJoins =
      ask.controls.retainedJoins := rfl

/-- A bound for the two output orders bounds the pulled orders in every
fitted room. Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,223–241,291–313`. -/
theorem laterOperandRequest_orders (rule : ListRule V Y G Z g) (place : Fin w → Option (Fin v))
    (parent : ListRequest m n k v b) (selected : Set (Fin w)) (ask : ListRequest m n k w b)
    (room : OrdinaryRoom n b) {bound : ℕ} (jet : ask.controls.jetOrder ≤ bound)
    (taylor : ask.controls.taylorOrder ≤ bound) :
    (rule.laterOperandRequest place parent selected ask room).controls.jetOrder ≤ bound + w * bound ∧
      (rule.laterOperandRequest place parent selected ask room).controls.taylorOrder ≤ bound + w * bound := by
  let demand (e : Fin w) := rule.need (rule.operand rule.top) (rule.next (ask.member e))
  have order (e : Fin w) : (demand e).jetOrder ≤ bound ∧ (demand e).taylorOrder ≤ bound :=
    ⟨((rule.need_orders _ _).1.trans (rule.next_keeps (ask.member e)).2.1).trans jet,
      ((rule.need_orders _ _).2.trans (rule.next_keeps (ask.member e)).2.2).trans taylor⟩
  have sumOrders (f : Fin w → ℕ) (fits : ∀ e, f e ≤ bound) : ∑ e, f e ≤ w * bound := by
    simpa [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin w)) f bound fun e _ => fits e
  change max ask.controls.jetOrder (∑ e, (demand e).jetOrder) ≤ bound + w * bound ∧
    max ask.controls.taylorOrder (∑ e, (demand e).taylorOrder) ≤ bound + w * bound
  exact ⟨max_le (jet.trans (Nat.le_add_right _ _))
      ((sumOrders _ fun e => (order e).1).trans (Nat.le_add_left _ _)),
    max_le (taylor.trans (Nat.le_add_right _ _))
      ((sumOrders _ fun e => (order e).2).trans (Nat.le_add_left _ _))⟩

/-- A joinless bounded selector can choose its order bound from the
selected items before seeing either fitted room or numerical ask. Source:
`03-separation.tex:91–112,191–205`; `04-calculus.tex:34–77,223–241`. -/
theorem laterOperandRequest_items_eq (rule : ListRule V Y G Z g) (place : Fin w → Option (Fin v))
    (parent : ListRequest m n k v b) (selected : Set (Fin w)) (ask reference : ListRequest m n k w b)
    (room referenceRoom : OrdinaryRoom n b) (joins : ask.controls.retainedJoins = reference.controls.retainedJoins)
    (items : ∀ e ∈ selected, ask.items e = reference.items e) (x : Fin v) :
    (rule.laterOperandRequest place parent selected ask room).items x =
      (rule.laterOperandRequest place parent selected reference referenceRoom).items x := by
  change gatherDemands (parent.items x) (fun e => rule.asked x (place e) (ask.member e)) (rule.readersOf place selected x) =
    gatherDemands (parent.items x) (fun e => rule.asked x (place e) (reference.member e)) (rule.readersOf place selected x)
  refine gatherDemands_congr _ _ fun e he base => ?_
  have selectedMember : e ∈ selected := by
    simp only [readersOf, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at he
    exact he.1
  have member : (reference.member e).SameListItems (ask.member e) := by
    change (reference.controls.withItems (reference.items e)).SameListItems (ask.controls.withItems (ask.items e))
    rw [items e selectedMember]
    exact PacketRequest.withItems_sameListItems joins
  have words : (ask.member e).derivatives = (reference.member e).derivatives :=
    (congrArg PacketRequest.derivatives (items e selectedMember) :
      (ask.items e).derivatives = (reference.items e).derivatives)
  exact rule.asked_join_congr x (place e) member words base

#print axioms laterOperandRequest_joins
#print axioms laterOperandRequest_orders
#print axioms laterOperandRequest_items_eq

end Hilbert16.CleanRoom.JointGrowth.ListRule
