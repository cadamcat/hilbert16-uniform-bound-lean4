import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.RetainedDependentListItems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsListItems
import Hilbert16.CleanRoom.Calculus.RetainedWordListDefs
import Hilbert16.CleanRoom.Calculus.RetainedWordListReframe
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Native answered lists of retained derivative words

An independent derivative is appended to the answered list of its operand,
with the output computed from the selected packet data. Repeating this
construction serves every requested word on its original chart.
Source: `04-calculus.tex:223–241,356–402,494–537`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart C}

/-- A member of a native list on the original served chart. -/
structure SelectedNativeMember (V : ServedChart C) (K : PacketCore Tag F n b) where
  size : ℕ
  atoms : Fin size → FrameAtom C
  selected : Fin size
  core : (atoms selected).core = K
  growth : Fin size → PacketRequest m n k b → ℝ
  shapes : ∀ e R Q, R.SameGrowthShape Q → growth e R = growth e Q
  answers : ListAnswers V atoms growth

namespace SelectedNativeMember

/-- Data for the selected core, read at that actual member of the list. -/
def dataAtMember (P : SelectedNativeMember V K) (D : PacketData K) : PacketData (P.atoms P.selected).core :=
  P.core.symm ▸ D

/-- Reading the data at the member leaves the selected derivative core unchanged. -/
theorem retainedStep_core (P : SelectedNativeMember V K) (D : PacketData K) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k)) :
    (DerivativeRule.retainedStepAtom (P.atoms P.selected) (P.dataAtMember D) slot).core =
      (retainedKept hm K D slot).core := by
  cases P with
  | mk size atoms selected same growth shapes answers =>
    cases same
    rfl

/-- Append the retained derivative on the original answered frame. -/
def appendRetained (P : SelectedNativeMember V K) (D : PacketData K) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k)) :
    SelectedNativeMember V (retainedKept hm K D slot).core := by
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
    answers := rule.extend P.answers placement placement.injective }
  · change (extendedList P.atoms Z (finSuccEquivLast (Fin.last P.size))).core = _
    simp only [finSuccEquivLast_last, extendedList]
    exact P.retainedStep_core D hm slot
  · intro e R Q same
    rcases placement e with _ | e'
    · exact operand.growth_sameShape (P.shapes P.selected) R Q same
    · exact P.shapes e' R Q same

end SelectedNativeMember

/-- The exact derivative list of each word, selected recursively in the same frame. -/
def retainedNativeMember (hm : 0 < m) (D : PacketData C) (root : SelectedNativeMember V C) :
    ∀ word : List (ComplexDerivativeSlot (n + k)), SelectedNativeMember V (retainedWordPacket hm C D word).1
  | [] => root
  | slot :: word =>
    (retainedNativeMember hm D root word).appendRetained (retainedWordPacket hm C D word).2 hm slot

/-- Read the native list for each word on its own served restriction. -/
def retainedNativeWordList (hm : 0 < m) (D : PacketData C) (root : SelectedNativeMember V C)
    (word : List (ComplexDerivativeSlot (n + k))) : RetainedWordList hm V D word :=
  let member := retainedNativeMember hm D root word
  RetainedWordList.ofNativeAnswers hm D word member.answers member.selected member.core member.shapes

#print axioms SelectedNativeMember.appendRetained
#print axioms retainedNativeWordList

end Hilbert16.CleanRoom.JointGrowth
