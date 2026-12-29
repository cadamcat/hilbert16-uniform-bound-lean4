import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.WordSymbolBounds
import Hilbert16.CleanRoom.Calculus.PreparedListExtension
import Hilbert16.CleanRoom.Calculus.PreparedWordReads
import Hilbert16.CleanRoom.Calculus.RetainedWordFrame
import Hilbert16.CleanRoom.Calculus.RetainedDependentListItems
/-! # A single prepared list of selected derivative words -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.RetestCompatibility.DerivativePassive

open ReserveDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C J K T : PacketCore Tag F n b} {V : ServedChart C} {hm : 0 < m} {D : PacketData C}

/-- A member of a prepared list on the original served chart. -/
structure SelectedPreparedMember (V : ServedChart C) (K : PacketCore Tag F n b) where
  size : ℕ
  atoms : Fin size → FrameAtom C
  selected : Fin size
  core : (atoms selected).core = K
  growth : Fin size → PacketRequest m n k b → ℝ
  shapes : ∀ e R Q, R.SameGrowthShape Q → growth e R = growth e Q
  answers : PreparedListAnswers V atoms growth

namespace SelectedPreparedMember

/-- Data for the selected core, read at that actual member of the list. -/
def dataAtMember (P : SelectedPreparedMember V K) (D : PacketData K) : PacketData (P.atoms P.selected).core :=
  P.core.symm ▸ D

/-- Reading the data at the member leaves the selected derivative core unchanged. -/
theorem retainedStep_core (P : SelectedPreparedMember V K) (D : PacketData K) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k)) :
    (DerivativeRule.retainedStepAtom (P.atoms P.selected) (P.dataAtMember D) slot).core =
      (retainedKept hm K D slot).core := by
  cases P with
  | mk size atoms selected same growth shapes answers =>
    cases same
    rfl

/-- Append the retained derivative on the original answered frame. -/
def appendRetained (P : SelectedPreparedMember V K) (D : PacketData K) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k)) :
    SelectedPreparedMember V (retainedKept hm K D slot).core := by
  have dependent := retainedDependent_listItemsRead (P.atoms P.selected).core (P.dataAtMember D)
  let operand := DerivativeRule.retainedOperandMap (slot := slot) dependent
  let rule := operand.rule (V := V) P.growth (P.shapes P.selected)
  let Z := DerivativeRule.retainedStepAtom (P.atoms P.selected) (P.dataAtMember D) slot
  let placement : Fin (P.size + 1) ≃ Option (Fin P.size) := finSuccEquivLast
  refine {
    size := P.size + 1
    atoms := fun e => extendedList P.atoms Z (placement e)
    selected := Fin.last P.size
    core := ?_
    growth := fun e => extendedGrowth P.growth (operand.growth (P.growth P.selected)) (placement e)
    shapes := ?_
    answers := rule.extendPrepared P.answers placement placement.injective }
  · change (extendedList P.atoms Z (finSuccEquivLast (Fin.last P.size))).core = _
    simp only [finSuccEquivLast_last, extendedList]
    exact P.retainedStep_core D hm slot
  · intro e R Q same
    rcases placement e with _ | e'
    · exact operand.growth_sameShape (P.shapes P.selected) R Q same
    · exact P.shapes e' R Q same

end SelectedPreparedMember

end Hilbert16.CleanRoom.JointGrowth
