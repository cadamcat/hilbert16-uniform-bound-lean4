import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationInitialSelection
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # Working cuts of the formed list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {Z : FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {g : PacketRequest m n k b → ℝ}

/-- The selected operands keep the transitions requested by the formed member. -/
theorem PaidAt.transition {rule : ListRule V Y G Z g} {working : ListRequest m n k v b}
    {items : PacketRequest m n k b} (paid : rule.PaidAt working items none)
    (o : rule.Slot) {t : TransitionRequest m} (h : t ∈ items.transitions) :
    t ∈ (working.member (rule.operand o)).transitions :=
  ((rule.need_pays _ _).refines.trans (paid o)).2.2.2.2.2.2.1 t h

variable (rule : ListRule V Y G Z g) (working : ListRequest m n k v b)
  (on : Set (Fin v) → Prop) (oldCuts : ∀ x, on {x} → WorkingCuts (Y x).core (working.member x))
  (onSubset : ∀ P P', P' ⊆ P → on P → on P')

/-- The background truncations of the new scalar: the canonical ones, or those of an operand in the answer. -/
def backgroundCutAt (items : PacketRequest m n k b) (paid : rule.PaidAt working items none)
    (selected : ∀ o, on {rule.operand o}) (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ items.transitions) (matchAt : t.Matches sign j 0) :
    PrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget :=
  match rule.backgrounds with
  | none => sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget
  | some o => moveCut (sameAtlas (Y (rule.operand o)) Z)
      ((oldCuts (rule.operand o) (selected o)).backgroundTruncation l sign j t (paid.transition o ht) matchAt)

theorem backgroundCutAt_terms (items : PacketRequest m n k b) (paid : rule.PaidAt working items none)
    (selected : ∀ o, on {rule.operand o}) (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ items.transitions) (matchAt : t.Matches sign j 0) {c : ℝ}
    (hc : c ∈ (rule.backgroundCutAt working on oldCuts items paid selected l sign j t ht matchAt).terms) :
    c ∈ (sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget).terms := by
  unfold backgroundCutAt at hc
  split at hc
  · exact hc
  · rename_i o _
    rw [((sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget).exact_terms c)]
    refine ⟨(((moveCut (sameAtlas (Y (rule.operand o)) Z) _).exact_terms c).mp hc).1, ?_⟩
    rw [moveCut_terms] at hc
    exact (oldCuts (rule.operand o) (selected o)).backgroundTruncation_terms l sign j t (paid.transition o ht) matchAt c hc

include onSubset in
theorem operandOnAt
    (selected : on {x | ∃ o, rule.member none o = x}) (o : rule.Slot) : on {rule.operand o} := by
  have here : rule.operand o ∈ {x | ∃ o, rule.member none o = x} := ⟨o, rfl⟩
  exact onSubset _ _ (singleton_subset_iff.mpr here) selected

/-- The truncations of a member of the longer list. -/
def cutsAt (R : PacketRequest m n k b) : ∀ q : Option (Fin v),
    on {x | ∃ o, rule.member q o = x} → rule.PaidAt working R q → rule.FittedAt working on oldCuts q R →
      WorkingCuts (extendedList Y Z q).core (working.controls.withItems R)
  | some x, selected, paid, fitted =>
      have here : x ∈ {y | ∃ o, rule.member (some x) o = y} := ⟨rule.top, rfl⟩
      (fitted (onSubset _ _ (singleton_subset_iff.mpr here) selected)).cuts (fun t h => paid.2.2.2.2.2.2.1 t h)
  | none, selected, paid, fitted =>
      have single := rule.operandOnAt on onSubset selected
      { truncation := fun t _ => sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget
        truncation_terms := fun t _ c hc =>
          (((sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget).exact_terms c).mp hc).2
        child_use := fun t ht c hc => (rule.children fitted.1).main t ht c hc
        backgroundTruncation := rule.backgroundCutAt working on oldCuts R paid single
        backgroundTruncation_terms := fun l sign j t ht matchAt c hc =>
          (((sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget).exact_terms c).mp
            (rule.backgroundCutAt_terms working on oldCuts R paid single l sign j t ht matchAt hc)).2
        background_child_use := fun l sign j t ht matchAt c hc => (rule.children fitted.1).background l sign j t ht matchAt c
          (rule.backgroundCutAt_terms working on oldCuts R paid single l sign j t ht matchAt hc) }

/-- The truncations of a member of the longer list: those of the answer for the old members, and those of the rule for
the new scalar. Source: `03-separation.tex:132–147`; `04-calculus.tex:141–158,291–354`. -/
def ChosenCutsAt (items : PacketRequest m n k b) :
    ∀ q, WorkingCuts (extendedList Y Z q).core (working.controls.withItems items) → Prop
  | some x, c => ∀ h : on {x}, (∀ t ht ht', c.truncation t ht = (oldCuts x h).truncation t ht') ∧
      ∀ l sign j t ht ht' matchAt, c.backgroundTruncation l sign j t ht matchAt =
        (oldCuts x h).backgroundTruncation l sign j t ht' matchAt
  | none, c => (∀ t ht, c.truncation t ht = sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget) ∧
      match rule.backgrounds with
      | none => ∀ l sign j t ht matchAt, c.backgroundTruncation l sign j t ht matchAt =
          sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget
      | some o => ∀ h : on {rule.operand o}, ∀ l sign j t ht ht' matchAt,
          c.backgroundTruncation l sign j t ht matchAt = moveCut (sameAtlas (Y (rule.operand o)) Z)
            ((oldCuts (rule.operand o) h).backgroundTruncation l sign j t ht' matchAt)

theorem cutsAt_chosen (R : PacketRequest m n k b) (q : Option (Fin v))
    (selected : on {x | ∃ o, rule.member q o = x}) (paid : rule.PaidAt working R q) (fitted : rule.FittedAt working on oldCuts q R) :
    rule.ChosenCutsAt working on oldCuts R q (rule.cutsAt working on oldCuts onSubset R q selected paid fitted) := by
  cases q with
  | some x => exact fun h => ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  | none =>
    refine ⟨fun _ _ => rfl, ?_⟩
    have read : (rule.cutsAt working on oldCuts onSubset R none selected paid fitted).backgroundTruncation =
        rule.backgroundCutAt working on oldCuts R paid (rule.operandOnAt on onSubset selected) := rfl
    rw [read]
    unfold backgroundCutAt
    split
    · exact fun _ _ _ _ _ _ => rfl
    · exact fun _ _ _ _ _ _ _ _ => rfl

/-- The truncations of a member of the longer list keep the children of the canonical ones. -/
theorem cutsAt_canonical
    (canonical : ∀ x (h : on {x}) t ht, ((oldCuts x h).truncation t ht).terms =
      (sourcePrefixTruncation (Y x).core.tree t.sign t.band t.prefixValues t.budget).terms)
    (R : PacketRequest m n k b) : ∀ (q : Option (Fin v))
    (selected : on {x | ∃ o, rule.member q o = x}) (paid : rule.PaidAt working R q) (fitted : rule.FittedAt working on oldCuts q R) t ht,
    ((rule.cutsAt working on oldCuts onSubset R q selected paid fitted).truncation t ht).terms =
      (sourcePrefixTruncation (extendedList Y Z q).core.tree t.sign t.band t.prefixValues t.budget).terms
  | some x, _, _, _, t, _ => canonical x _ t _
  | none, _, _, _, _, _ => rfl

#print axioms cutsAt_chosen
#print axioms cutsAt_canonical

end Hilbert16.CleanRoom.JointGrowth.ListRule
