import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedListExtensionSelections
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleReply
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedListRule
/-! # The selected cuts and replies of a prepared list extension -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}
  (rule : ListRule V Y G Z g) (S : PreparedListAnswers V Y G)

private def preparedBackgroundCutAt (background : Option rule.Slot) (a : S.Answer)
    (items : PacketRequest m n k b) (paid : (listRule_zero rule).Paid S a items none)
    (on : ∀ o, S.On a {rule.operand o}) (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ ((S.working a).controls.withItems items).transitions) (matchAt : t.Matches sign j 0) :
    PrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget :=
  match background with
  | none => sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget
  | some o => moveCut (sameAtlas (Y (rule.operand o)) Z)
      ((S.cuts a (rule.operand o) (on o)).backgroundTruncation l sign j t (paid.transition o (show t ∈ items.transitions from ht)) matchAt)

/-- The background truncations of the new scalar: the canonical ones, or those of an operand in the answer. -/
def preparedBackgroundCut (a : S.Answer) (items : PacketRequest m n k b)
    (paid : (listRule_zero rule).Paid S a items none) (on : ∀ o, S.On a {rule.operand o})
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ ((S.working a).controls.withItems items).transitions) (matchAt : t.Matches sign j 0) :
    PrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget :=
  rule.preparedBackgroundCutAt S rule.backgrounds a items paid on l sign j t ht matchAt

theorem preparedBackgroundCut_terms (a : S.Answer) (items : PacketRequest m n k b) (paid : (listRule_zero rule).Paid S a items none)
    (on : ∀ o, S.On a {rule.operand o}) (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ ((S.working a).controls.withItems items).transitions) (matchAt : t.Matches sign j 0) {c : ℝ}
    (hc : c ∈ (rule.preparedBackgroundCut S a items paid on l sign j t ht matchAt).terms) :
    c ∈ (sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget).terms := by
  unfold preparedBackgroundCut preparedBackgroundCutAt at hc
  split at hc
  · exact hc
  · rename_i o _
    rw [((sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget).exact_terms c)]
    refine ⟨(((moveCut (sameAtlas (Y (rule.operand o)) Z) _).exact_terms c).mp hc).1, ?_⟩
    rw [moveCut_terms] at hc
    exact (S.cuts a (rule.operand o) (on o)).backgroundTruncation_terms l sign j t (paid.transition o (show t ∈ items.transitions from ht)) matchAt c hc

theorem preparedOperandOn {rule : ListRule V Y G Z g} {S : PreparedListAnswers V Y G} {a : S.Answer}
    (on : S.On a {x | ∃ o, rule.member none o = x}) (o : rule.Slot) : S.On a {rule.operand o} := by
  have here : rule.operand o ∈ {x | ∃ o, rule.member none o = x} := ⟨o, rfl⟩
  exact S.on_subset a _ _ (singleton_subset_iff.mpr here) on

/-- The truncations of a member of the longer list. -/
def preparedCuts (a : S.Answer) (R : PacketRequest m n k b) : ∀ q : Option (Fin v),
    S.On a {x | ∃ o, rule.member q o = x} → (listRule_zero rule).Paid S a R q → rule.PreparedFitted S a q R →
      WorkingCuts (extendedList Y Z q).core ((S.working a).controls.withItems R)
  | some x, on, paid, fitted =>
      have here : x ∈ {y | ∃ o, rule.member (some x) o = y} := ⟨rule.top, rfl⟩
      (fitted (S.on_subset a _ _ (singleton_subset_iff.mpr here) on)).cuts (fun t h => paid.2.2.2.2.2.2.1 t h)
  | none, on, paid, fitted =>
      have single := preparedOperandOn on
      { truncation := fun t _ => sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget
        truncation_terms := fun t _ c hc =>
          (((sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget).exact_terms c).mp hc).2
        child_use := fun t ht c hc => (rule.children fitted.1).main t ht c hc
        backgroundTruncation := rule.preparedBackgroundCut S a R paid single
        backgroundTruncation_terms := fun l sign j t ht matchAt c hc =>
          (((sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget).exact_terms c).mp
            (rule.preparedBackgroundCut_terms S a R paid single l sign j t ht matchAt hc)).2
        background_child_use := fun l sign j t ht matchAt c hc => (rule.children fitted.1).background l sign j t ht matchAt c
          (rule.preparedBackgroundCut_terms S a R paid single l sign j t ht matchAt hc) }

theorem preparedCuts_chosen (a : S.Answer) (R : PacketRequest m n k b) (q : Option (Fin v))
    (on : S.On a {x | ∃ o, rule.member q o = x}) (paid : (listRule_zero rule).Paid S a R q) (fitted : rule.PreparedFitted S a q R) :
    (listRule_zero rule).Cuts S a R q (rule.preparedCuts S a R q on paid fitted) := by
  cases q with
  | some x => exact fun h => ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  | none =>
    refine ⟨fun _ _ => rfl, ?_⟩
    have read : (rule.preparedCuts S a R none on paid fitted).backgroundTruncation =
        rule.preparedBackgroundCut S a R paid (preparedOperandOn on) := rfl
    rw [read]
    have choice : rule.backgrounds = none ∨ ∃ o, rule.backgrounds = some o := by
      cases rule.backgrounds with
      | none => exact Or.inl rfl
      | some o => exact Or.inr ⟨o, rfl⟩
    rcases choice with h | ⟨o, h⟩ <;>
      simp only [listRule_zero, preparedBackgroundCut, h, preparedBackgroundCutAt] <;> intros <;> rfl

/-- The truncations of a member of the longer list keep the children of the canonical ones. -/
theorem preparedCuts_canonical (a : S.Answer) (R : PacketRequest m n k b) : ∀ (q : Option (Fin v))
    (on : S.On a {x | ∃ o, rule.member q o = x}) (paid : (listRule_zero rule).Paid S a R q) (fitted : rule.PreparedFitted S a q R) t ht,
    ((rule.preparedCuts S a R q on paid fitted).truncation t ht).terms =
      (sourcePrefixTruncation (extendedList Y Z q).core.tree t.sign t.band t.prefixValues t.budget).terms
  | some x, _, _, _, t, _ => S.cuts_canonical a x _ t _
  | none, _, _, _, _, _ => rfl

#print axioms preparedCuts_chosen
#print axioms preparedCuts_canonical

end Hilbert16.CleanRoom.JointGrowth.ListRule
