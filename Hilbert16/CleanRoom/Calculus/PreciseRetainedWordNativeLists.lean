import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreciseMember
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.PreciseListExtension
import Hilbert16.CleanRoom.Calculus.PreciseRetainedWordListDefs
import Hilbert16.CleanRoom.Calculus.PreciseRetainedWordListReframe
import Hilbert16.CleanRoom.Calculus.RetainedDependentListItems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsListItems
import Hilbert16.CleanRoom.Calculus.SelectedAnswerPrecision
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

namespace PreciseNativeMember

/-- Data for the selected core, read at that actual member of the list. -/
def dataAtMember (P : PreciseNativeMember V K) (D : PacketData K) : PacketData (P.atoms P.selected).core :=
  P.core.symm ▸ D

/-- Reading the data at the member leaves the selected derivative core unchanged. -/
theorem retainedStep_core (P : PreciseNativeMember V K) (D : PacketData K) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k)) :
    (DerivativeRule.retainedStepAtom (P.atoms P.selected) (P.dataAtMember D) slot).core =
      (retainedKept hm K D slot).core := by
  cases P with
  | mk size atoms selected same growth shapes answers precision =>
    cases same
    rfl

/-- Append the retained derivative with the two precision bounds on its exact answers. -/
def appendRetained (P : PreciseNativeMember V K) (D : PacketData K) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k)) :
    PreciseNativeMember V (retainedKept hm K D slot).core := by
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
    answers := rule.extend P.answers placement placement.injective
    precision := DerivativeRule.precise_retained_extend (P.dataAtMember D) slot dependent P.answers
      (P.shapes P.selected) P.precision }
  · change (extendedList P.atoms Z (finSuccEquivLast (Fin.last P.size))).core = _
    simp only [finSuccEquivLast_last, extendedList]
    exact P.retainedStep_core D hm slot
  · intro e R Q same
    rcases placement e with _ | e'
    · exact operand.growth_sameShape (P.shapes P.selected) R Q same
    · exact P.shapes e' R Q same

end PreciseNativeMember

/-- The exact derivative list of each word, selected recursively in the same frame. -/
def retainedPreciseNativeMember (hm : 0 < m) (D : PacketData C) (root : PreciseNativeMember V C) :
    ∀ word : List (ComplexDerivativeSlot (n + k)), PreciseNativeMember V (retainedWordPacket hm C D word).1
  | [] => root
  | slot :: word =>
    (retainedPreciseNativeMember hm D root word).appendRetained (retainedWordPacket hm C D word).2 hm slot

/-- Read the native list for each word on its own served restriction. -/
def retainedPreciseNativeWordList (hm : 0 < m) (D : PacketData C) (root : PreciseNativeMember V C)
    (word : List (ComplexDerivativeSlot (n + k))) : PreciseRetainedWordList hm V D word :=
  let member := retainedPreciseNativeMember hm D root word
  PreciseRetainedWordList.ofNativeAnswers hm D word member.answers member.selected member.core member.shapes member.precision

#print axioms PreciseNativeMember.appendRetained
#print axioms retainedPreciseNativeWordList

end Hilbert16.CleanRoom.JointGrowth
