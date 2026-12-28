import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.PreparedListExtension
import Hilbert16.CleanRoom.Calculus.PreparedListExtensionSelections
import Hilbert16.CleanRoom.Calculus.RetainedDependentListItems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsListItems
import Hilbert16.CleanRoom.Calculus.SelectedDerivativeChain
import Hilbert16.CleanRoom.Calculus.SelectedDerivativeLists
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawListRuleReply
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedListRule
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # A single prepared list of selected derivative words -/

set_option autoImplicit false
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

private abbrev Word (d : ℕ) := List (ComplexDerivativeSlot d)

/-- Read another occurrence of the same answered list. -/
private def SelectedPreparedMember.atOccurrence (M : SelectedPreparedMember V K) (i : Fin M.size)
    (core : (M.atoms i).core = T) : SelectedPreparedMember V T :=
  ⟨M.size, M.atoms, i, core, M.growth, M.shapes, M.answers⟩

private theorem SelectedPreparedMember.appendRetained_old (M : SelectedPreparedMember V K)
    (data : PacketData K) (positive : 0 < m) (slot : ComplexDerivativeSlot (n + k)) (i : Fin M.size) :
    (M.appendRetained data positive slot).atoms i.castSucc = M.atoms i := by
  change extendedList M.atoms _ (finSuccEquivLast i.castSucc) = _
  rw [finSuccEquivLast_castSucc]
  rfl

/-- A common answer of the longer list reads an answer of the old list
with the same controls and reserve, paying all retained occurrences. -/
def SelectedPreparedMember.ReadsOldAnswers (M : SelectedPreparedMember V J) (N : SelectedPreparedMember V K)
    (castIndex : Fin M.size ↪ Fin N.size) : Prop :=
  ∀ a : N.answers.Answer, N.answers.On a univ →
    ∃ b : M.answers.Answer, M.answers.On b univ ∧
      (N.answers.working a).controls = (M.answers.working b).controls ∧
      N.answers.reserve a = M.answers.reserve b ∧
      ∀ i, ((N.answers.working a).member (castIndex i)).Refines ((M.answers.working b).member i)

private theorem SelectedPreparedMember.ReadsOldAnswers.appendRetained (M : SelectedPreparedMember V J)
    (data : PacketData J) (positive : 0 < m) (slot : ComplexDerivativeSlot (n + k)) :
    M.ReadsOldAnswers (M.appendRetained data positive slot) Fin.castSuccEmb := by
  intro a on
  have dependent := retainedDependent_listItemsRead (M.atoms M.selected).core (M.dataAtMember data)
  let operand := DerivativeRule.retainedOperandMap (slot := slot) dependent
  let rule := operand.rule (V := V) M.growth (M.shapes M.selected)
  let ans : PreparedLongAnswer M.answers (M.size + 1) := a
  have on' : (rule.extendPrepared M.answers finSuccEquivLast finSuccEquivLast.injective).On ans univ := on
  refine ⟨ans.inner, M.answers.on_subset _ _ _ ?_ on'.1, rfl, rfl, fun i => ?_⟩
  · intro i _
    exact ListRule.mem_reads (rule := rule) (P := univ) (mem_univ i.castSucc)
      (finSuccEquivLast_castSucc i) rule.top
  · have paid := (on'.2 i.castSucc (mem_univ _)).1
    rw [finSuccEquivLast_castSucc] at paid
    exact paid

private theorem SelectedPreparedMember.ReadsOldAnswers.trans (M : SelectedPreparedMember V C)
    (N : SelectedPreparedMember V K) (O : SelectedPreparedMember V T)
    {castIndex : Fin M.size ↪ Fin N.size} {castNext : Fin N.size ↪ Fin O.size}
    (old : M.ReadsOldAnswers N castIndex) (next : N.ReadsOldAnswers O castNext) :
    M.ReadsOldAnswers O (castIndex.trans castNext) := by
  intro a on
  obtain ⟨b, onB, controlsB, reserveB, paysB⟩ := next a on
  obtain ⟨c, onC, controlsC, reserveC, paysC⟩ := old b onB
  exact ⟨c, onC, controlsB.trans controlsC, reserveB.trans reserveC, fun i => (paysB (castIndex i)).trans (paysC i)⟩

/-- Append one selected word starting from the original occurrence. Every
old occurrence remains in the extended list. Source:
`04-calculus.tex:223–241,245–313,356–402`. -/
theorem SelectedDerivativePackets.exists_preparedWordExtension_preserving (P : SelectedDerivativePackets hm D)
    (M : SelectedPreparedMember V C) (w : Word (n + k))
    (property : PacketCore Tag F n b → Prop) (original : ∀ i, property (M.atoms i).core)
    (derived : ∀ u, property (P.packet u)) :
    ∃ (out : SelectedPreparedMember V (P.packet w)) (insert : Fin M.size ↪ Fin out.size),
      (∀ i, out.atoms (insert i) = M.atoms i) ∧ M.ReadsOldAnswers out insert ∧
      ∀ i, property (out.atoms i).core := by
  induction w with
  | nil =>
    let out := M.atOccurrence M.selected (M.core.trans (congrArg Sigma.fst P.root).symm)
    exact ⟨out, Function.Embedding.refl _, (fun _ => rfl), fun a h =>
      ⟨a, h, rfl, rfl, fun i => ((M.answers.working a).member i).refines_refl⟩, original⟩
  | cons slot w ih =>
    obtain ⟨prior, insert, old, read, priorProperty⟩ := ih
    let appended := prior.appendRetained (P.data w) hm slot
    let out := appended.atOccurrence appended.selected (appended.core.trans (P.kept w slot))
    refine ⟨out, insert.trans Fin.castSuccEmb, ?_, ?_, ?_⟩
    · intro i
      change appended.atoms (insert i).castSucc = M.atoms i
      exact (prior.appendRetained_old (P.data w) hm slot (insert i)).trans (old i)
    · exact SelectedPreparedMember.ReadsOldAnswers.trans M prior appended read
        (SelectedPreparedMember.ReadsOldAnswers.appendRetained prior (P.data w) hm slot)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact out.core.symm ▸ derived (slot :: w)
      · change property (appended.atoms j.castSucc).core
        rw [prior.appendRetained_old (P.data w) hm slot j]
        exact priorProperty j

/-- A finite family of selected words belongs to one answered list on the
original frame. The root occurrence and the computed core of each word
are kept throughout the append operations. Source:
`04-calculus.tex:223–241,245–313,356–402`. -/
theorem SelectedDerivativePackets.exists_sharedPreparedList_preserving (P : SelectedDerivativePackets hm D)
    (M : SelectedPreparedMember V C) (words : List (Word (n + k)))
    (property : PacketCore Tag F n b → Prop) (original : ∀ i, property (M.atoms i).core)
    (derived : ∀ u, property (P.packet u)) :
    ∃ (out : SelectedPreparedMember V C) (insert : Fin M.size ↪ Fin out.size),
      (∀ i, out.atoms (insert i) = M.atoms i) ∧ M.ReadsOldAnswers out insert ∧
      (∀ w ∈ words, ∃ i : Fin out.size, (out.atoms i).core = P.packet w) ∧
      ∀ i, property (out.atoms i).core := by
  induction words with
  | nil => exact ⟨M, Function.Embedding.refl _, fun _ => rfl,
      (fun a h => ⟨a, h, rfl, rfl, fun i => ((M.answers.working a).member i).refines_refl⟩),
      (fun _ h => (List.not_mem_nil h).elim), original⟩
  | cons w tail ih =>
    obtain ⟨prior, embed, old, read, found, priorProperty⟩ := ih
    obtain ⟨next, insert, preserved, project, nextProperty⟩ :=
      P.exists_preparedWordExtension_preserving prior w property priorProperty derived
    let root := insert prior.selected
    let out := next.atOccurrence root ((congrArg FrameAtom.core (preserved prior.selected)).trans prior.core)
    refine ⟨out, embed.trans insert, (fun i => (preserved (embed i)).trans (old i)),
      SelectedPreparedMember.ReadsOldAnswers.trans M prior next read project, ?_, nextProperty⟩
    intro u mem
    rcases List.mem_cons.mp mem with rfl | tailMem
    · exact ⟨next.selected, next.core⟩
    · obtain ⟨i, core⟩ := found u tailMem
      exact ⟨insert i, (congrArg FrameAtom.core (preserved i)).trans core⟩


/-- Append one selected word starting from the original occurrence. Every
old occurrence remains in the extended list. Source:
`04-calculus.tex:223–241,245–313,356–402`. -/
theorem SelectedDerivativePackets.exists_preparedWordExtension_withAnswers (P : SelectedDerivativePackets hm D)
    (M : SelectedPreparedMember V C) (w : Word (n + k)) :
    ∃ (out : SelectedPreparedMember V (P.packet w)) (insert : Fin M.size ↪ Fin out.size),
      (∀ i, out.atoms (insert i) = M.atoms i) ∧ M.ReadsOldAnswers out insert := by
  obtain ⟨out, insert, old, read, _⟩ :=
    P.exists_preparedWordExtension_preserving M w (fun _ => True) (fun _ => trivial) (fun _ => trivial)
  exact ⟨out, insert, old, read⟩

/-- A finite family of selected words belongs to one answered list on the
original frame. The root occurrence and the computed core of each word
are kept throughout the append operations. Source:
`04-calculus.tex:223–241,245–313,356–402`. -/
theorem SelectedDerivativePackets.exists_sharedPreparedList (P : SelectedDerivativePackets hm D)
    (M : SelectedPreparedMember V C) (words : List (Word (n + k))) :
    ∃ (out : SelectedPreparedMember V C) (insert : Fin M.size ↪ Fin out.size),
      (∀ i, out.atoms (insert i) = M.atoms i) ∧ M.ReadsOldAnswers out insert ∧
      ∀ w ∈ words, ∃ i : Fin out.size, (out.atoms i).core = P.packet w := by
  obtain ⟨out, insert, old, read, served, _⟩ :=
    P.exists_sharedPreparedList_preserving M words (fun _ => True) (fun _ => trivial) (fun _ => trivial)
  exact ⟨out, insert, old, read, served⟩

#print axioms SelectedPreparedMember.appendRetained
#print axioms SelectedDerivativePackets.exists_preparedWordExtension_withAnswers
#print axioms SelectedDerivativePackets.exists_sharedPreparedList_preserving
#print axioms SelectedDerivativePackets.exists_sharedPreparedList

end Hilbert16.CleanRoom.JointGrowth
