import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedListExtensionSelections
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionReply
import Hilbert16.CleanRoom.Calculus.ScheduledFixedItems
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPreparedListRule
/-! # The selected cuts and replies of a scheduled list extension -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}
  (rule : ListRule V Y G Z g) (S : PreparedListAnswerData V Y G)

/-- The selected ordinary room and cuts fit the demands of each member
in the longer prepared list. -/
def ScheduledFitted (S : PreparedListAnswerData V Y G) (a : S.Answer) : Option (Fin v) → PacketRequest m n k b → Prop
  | some x, R => ∀ h : S.On a {x}, CutsClosed (S.cuts a x h) R
  | none, R => (rule.Closed R ∧ R.retainedJoins = (S.working a).controls.retainedJoins ∧
      ListsFixedZeros Z.core R) ∧ FitsAll Z.core (S.working a).controls.ordinary R

private def scheduledBackgroundCutAt (background : Option rule.Slot) (a : S.Answer)
    (items : PacketRequest m n k b) (paid : (listRule_zero rule).PaidAtAnswer S a items none)
    (on : ∀ o, S.On a {rule.operand o}) (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ ((S.working a).controls.withItems items).transitions) (matchAt : t.Matches sign j 0) :
    PrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget :=
  match background with
  | none => sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget
  | some o => moveCut (sameAtlas (Y (rule.operand o)) Z)
      ((S.cuts a (rule.operand o) (on o)).backgroundTruncation l sign j t (paid.transition o (show t ∈ items.transitions from ht)) matchAt)

/-- The background truncations of the new scalar: the canonical ones, or those of an operand in the answer. -/
def scheduledBackgroundCut (a : S.Answer) (items : PacketRequest m n k b)
    (paid : (listRule_zero rule).PaidAtAnswer S a items none) (on : ∀ o, S.On a {rule.operand o})
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ ((S.working a).controls.withItems items).transitions) (matchAt : t.Matches sign j 0) :
    PrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget :=
  rule.scheduledBackgroundCutAt S rule.backgrounds a items paid on l sign j t ht matchAt

theorem scheduledBackgroundCut_terms (a : S.Answer) (items : PacketRequest m n k b) (paid : (listRule_zero rule).PaidAtAnswer S a items none)
    (on : ∀ o, S.On a {rule.operand o}) (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ ((S.working a).controls.withItems items).transitions) (matchAt : t.Matches sign j 0) {c : ℝ}
    (hc : c ∈ (rule.scheduledBackgroundCut S a items paid on l sign j t ht matchAt).terms) :
    c ∈ (sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget).terms := by
  unfold scheduledBackgroundCut scheduledBackgroundCutAt at hc
  split at hc
  · exact hc
  · rename_i o _
    rw [((sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget).exact_terms c)]
    refine ⟨(((moveCut (sameAtlas (Y (rule.operand o)) Z) _).exact_terms c).mp hc).1, ?_⟩
    rw [moveCut_terms] at hc
    exact (S.cuts a (rule.operand o) (on o)).backgroundTruncation_terms l sign j t (paid.transition o (show t ∈ items.transitions from ht)) matchAt c hc

theorem scheduledOperandOn {rule : ListRule V Y G Z g} {S : PreparedListAnswerData V Y G} {a : S.Answer}
    (on : S.On a {x | ∃ o, rule.member none o = x}) (o : rule.Slot) : S.On a {rule.operand o} := by
  have here : rule.operand o ∈ {x | ∃ o, rule.member none o = x} := ⟨o, rfl⟩
  exact S.on_subset a _ _ (singleton_subset_iff.mpr here) on

/-- The truncations of a member of the longer list. -/
def scheduledCuts (a : S.Answer) (R : PacketRequest m n k b) : ∀ q : Option (Fin v),
    S.On a {x | ∃ o, rule.member q o = x} → (listRule_zero rule).PaidAtAnswer S a R q → rule.ScheduledFitted S a q R →
      WorkingCuts (extendedList Y Z q).core ((S.working a).controls.withItems R)
  | some x, on, paid, fitted =>
      have here : x ∈ {y | ∃ o, rule.member (some x) o = y} := ⟨rule.top, rfl⟩
      (fitted (S.on_subset a _ _ (singleton_subset_iff.mpr here) on)).cuts (fun t h => paid.2.2.2.2.2.2.1 t h)
  | none, on, paid, fitted =>
      have single := scheduledOperandOn on
      { truncation := fun t _ => sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget
        truncation_terms := fun t _ c hc =>
          (((sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget).exact_terms c).mp hc).2
        child_use := fun t ht c hc => (rule.children fitted.1.1).main t ht c hc
        backgroundTruncation := rule.scheduledBackgroundCut S a R paid single
        backgroundTruncation_terms := fun l sign j t ht matchAt c hc =>
          (((sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget).exact_terms c).mp
            (rule.scheduledBackgroundCut_terms S a R paid single l sign j t ht matchAt hc)).2
        background_child_use := fun l sign j t ht matchAt c hc => (rule.children fitted.1.1).background l sign j t ht matchAt c
          (rule.scheduledBackgroundCut_terms S a R paid single l sign j t ht matchAt hc) }

theorem scheduledCuts_chosen (a : S.Answer) (R : PacketRequest m n k b) (q : Option (Fin v))
    (on : S.On a {x | ∃ o, rule.member q o = x}) (paid : (listRule_zero rule).PaidAtAnswer S a R q) (fitted : rule.ScheduledFitted S a q R) :
    (listRule_zero rule).CutsAtAnswer S a R q (rule.scheduledCuts S a R q on paid fitted) := by
  cases q with
  | some x => exact fun h => ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  | none =>
    refine ⟨fun _ _ => rfl, ?_⟩
    have read : (rule.scheduledCuts S a R none on paid fitted).backgroundTruncation =
        rule.scheduledBackgroundCut S a R paid (scheduledOperandOn on) := rfl
    rw [read]
    have choice : rule.backgrounds = none ∨ ∃ o, rule.backgrounds = some o := by
      cases rule.backgrounds with
      | none => exact Or.inl rfl
      | some o => exact Or.inr ⟨o, rfl⟩
    rcases choice with h | ⟨o, h⟩ <;>
      simp only [listRule_zero, scheduledBackgroundCut, h, scheduledBackgroundCutAt] <;> intros <;> rfl

/-- The truncations of a member of the longer list keep the children of the canonical ones. -/
theorem scheduledCuts_canonical (a : S.Answer) (R : PacketRequest m n k b) : ∀ (q : Option (Fin v))
    (on : S.On a {x | ∃ o, rule.member q o = x}) (paid : (listRule_zero rule).PaidAtAnswer S a R q) (fitted : rule.ScheduledFitted S a q R) t ht,
    ((rule.scheduledCuts S a R q on paid fitted).truncation t ht).terms =
      (sourcePrefixTruncation (extendedList Y Z q).core.tree t.sign t.band t.prefixValues t.budget).terms
  | some x, _, _, _, t, _ => S.cuts_canonical a x _ t _
  | none, _, _, _, _, _ => rfl

#print axioms scheduledCuts_chosen
#print axioms scheduledCuts_canonical

end Hilbert16.CleanRoom.JointGrowth.ListRule
