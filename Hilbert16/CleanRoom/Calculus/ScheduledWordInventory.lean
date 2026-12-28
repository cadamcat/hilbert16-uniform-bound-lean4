import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.RetainedDependentListItems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsListItems
import Hilbert16.CleanRoom.Calculus.ScheduledDerivativeCuts
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledWordData
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The finite inventory of derivative words

Append the slots of each requested word to the same growing list.
Every earlier occurrence remains available, including the initial
scalar. Each new derivative uses the actual data of its preceding
word, and reads the earlier source on the same chart.
Source: `03-separation.tex:91–112,142–172,1335–1354`,
`04-calculus.tex:34–77,223–241,356–402,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ScheduledWordData

open Set Hilbert16.Blueprint Hilbert16.RetestCompatibility.DerivativePassive
open ReserveDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K T : PacketCore Tag F n b} {V : ServedChart K}

def Sourced (M : ScheduledWordData V C) : Prop :=
  M.Selected ∧ M.answers.UniformFloors ∧ ∀ x, ∃ inside : (M.atoms x).core.realDomain ⊆ K.realDomain,
    M.answers.LocalSources M.shapes x inside

def Includes (M : ScheduledWordData V C) (N : ScheduledWordData V T) : Prop :=
  ∀ i, ∃ j, (N.atoms j).core = (M.atoms i).core

theorem Includes.trans {L : PacketCore Tag F n b}
    {M : ScheduledWordData V C} {N : ScheduledWordData V T} {A : ScheduledWordData V L}
    (mn : M.Includes N) (na : N.Includes A) : M.Includes A := by
  intro i
  obtain ⟨j, same⟩ := mn i
  obtain ⟨l, eq⟩ := na j
  exact ⟨l, eq.trans same⟩

def atOccurrence (M : ScheduledWordData V C) (x : Fin M.size) (same : (M.atoms x).core = T) :
    ScheduledWordData V T :=
  ⟨M.size, M.atoms, x, same, M.growth, M.shapes, M.answers⟩

variable (M : ScheduledWordData V C) (D : PacketData C) (hm : 0 < m)

theorem includes_append (slot : ComplexDerivativeSlot (n + k)) :
    M.Includes (M.appendRetained D hm slot) := by
  intro i
  refine ⟨i.castSucc, ?_⟩
  let Z := DerivativeRule.retainedStepAtom (M.atoms M.selected) (M.dataAtMember D) slot
  change (extendedList M.atoms Z (finSuccEquivLast i.castSucc)).core = _
  rw [finSuccEquivLast_castSucc]
  rfl

set_option maxHeartbeats 4200000 in
theorem Sourced.append (selected : M.Sourced) (operands : DerivativeRule.PreparedOperands K)
    (slot : ComplexDerivativeSlot (n + k)) : (M.appendRetained D hm slot).Sourced := by
  let dependent := retainedDependent_listItemsRead (M.atoms M.selected).core (M.dataAtMember D)
  let operand := DerivativeRule.scheduledOperand (slot := slot) dependent
  let rule := operand.rule (V := V) M.growth (M.shapes M.selected)
  let Z := DerivativeRule.retainedStepAtom (M.atoms M.selected) (M.dataAtMember D) slot
  let place : Fin (M.size + 1) ≃ Option (Fin M.size) := finSuccEquivLast
  let N := M.appendRetained D hm slot
  have inside (i) : (M.atoms i).core.realDomain ⊆ K.realDomain := (selected.2.2 i).choose
  have fits (i : Fin (M.size + 1)) : (extendedList M.atoms Z (place i)).core.realDomain ⊆ K.realDomain := by
    cases place i with
    | some j => exact inside j
    | none =>
      change Z.core.realDomain ⊆ K.realDomain
      have eq : Z.core = (retainedKept hm C D slot).core := M.retainedStep_core D hm slot
      rw [eq]
      exact (retainedKept hm C D slot).restriction.real_subset.trans (M.core ▸ inside M.selected)
  obtain ⟨chosen, paid⟩ := M.selected_appendRetained selected.1 selected.2.1 operands D hm slot
  refine ⟨chosen, paid, fun e => ⟨fits e, ?_⟩⟩
  let x := rule.member (place e) rule.top
  exact rule.extendedLocalSources M.answers place e x ⟨e, mem_singleton e, rule.top, rfl⟩ (inside x)
    (fits e) M.shapes N.shapes (selected.2.2 x).choose_spec

theorem Sourced.word (sources : M.Sourced) (operands : DerivativeRule.PreparedOperands K)
    (w : List (ComplexDerivativeSlot (n + k))) :
    (scheduledWordData hm D M w).Sourced ∧ M.Includes (scheduledWordData hm D M w) := by
  induction w with
  | nil => exact ⟨sources, fun i => ⟨i, rfl⟩⟩
  | cons slot w ih =>
    let N := scheduledWordData hm D M w
    let d := (retainedWordPacket hm C D w).2
    exact ⟨Sourced.append N d hm ih.1 operands slot, ih.2.trans (N.includes_append d hm slot)⟩

theorem Sourced.finite (sources : M.Sourced) (operands : DerivativeRule.PreparedOperands K)
    {words : Set (List (ComplexDerivativeSlot (n + k)))} (finite : words.Finite) :
    ∃ N : ScheduledWordData V C, N.Sourced ∧ M.Includes N ∧
      ∀ w ∈ words, ∃ i, (N.atoms i).core = (retainedWordPacket hm C D w).1 := by
  induction words, finite using Set.Finite.induction_on with
  | empty => exact ⟨M, sources, fun i => ⟨i, rfl⟩, fun _ h => (notMem_empty _ h).elim⟩
  | @insert w words _ _ ih =>
    obtain ⟨N, valid, keeps, indices⟩ := ih
    obtain ⟨formed, old⟩ := Sourced.word N D hm valid operands w
    let A := scheduledWordData hm D N w
    obtain ⟨x, same⟩ := old N.selected
    let B := A.atOccurrence x (same.trans N.core)
    refine ⟨B, formed, keeps.trans old, fun t ht => ?_⟩
    rcases Set.mem_insert_iff.mp ht with rfl | earlier
    · exact ⟨A.selected, A.core⟩
    obtain ⟨i, eq⟩ := indices t earlier
    obtain ⟨j, read⟩ := old i
    exact ⟨j, read.trans eq⟩

#print axioms Sourced.append
#print axioms Sourced.word
#print axioms Sourced.finite

end Hilbert16.CleanRoom.JointGrowth.ScheduledWordData
