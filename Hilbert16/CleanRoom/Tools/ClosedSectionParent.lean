import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.PromotionSectionPrefix
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StageStarts
import Hilbert16.CleanRoom.Tools.StoredCenterStart
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # The parent before the center section on a block which retests its stages

A block which retests the stages of a projected center pairs the zero section
of the center with a zero section of its start, and every later selection with
a selection. The comparison at the parent before the section is a stage
comparison of the block: it is closed in the strict form and compares the
stages on its own clock. Source: `04-calculus.tex:1107–1144`,
`05-elimination.tex:233–245,383–401,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A closed comparison compares the stages on its clock. -/
theorem Closed.sameStage {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (h : p.Closed s strict) : p.SameStage s := by
  cases h with
  | unchanged X => exact identity_sameStage X
  | stage here _ => exact here.1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- On a closed block which retests the stages of a projected center, the
parent before the center section is paired with the parent before a zero
section of the start, by a strict closed stage comparison. The start is that
section followed by selections. -/
theorem _root_.Hilbert16.CleanRoom.Segment.RetestsStagesPlain.section_parent {Z I V : Endpoint source}
    {B : Segment Z I V} (stages : B.RetestsStagesPlain) (closed : B.retention.Closed B.clock)
    {W J : Endpoint source} (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select) :
    ∃ (U K : Endpoint source) (before : K.Earlier I) (g : Retention W U) (t : ℕ → ℕ)
      (sec : SectionOf U K), g.SameStage t ∧ g.Closed t ∧ W.d = U.d ∧ B.retention.sameInsertion g ∧
      (g.ordinary (Fin.cast sect.1.symm (Fin.last J.n))).val = K.n ∧
      (∀ᶠ a in atTop, t (U.indexAt I (sec.2.2.2.1.trans before) a) =
        W.indexAt Z (sect.2.2.2.1.trans pick) (B.clock a)) ∧
      ∃ rest : List Instruction, I.instructions = K.instructions ++ rest ∧ ∀ i ∈ rest, i = .select := by
  rcases stages with ⟨rfl,hid,hc⟩ | ⟨skip,front,whole,_,_⟩
  · have hB : B.retention = Retention.identity _ := eq_of_heq hid
    refine ⟨W,J,pick,Retention.identity W,id,sect,identity_sameStage W,.unchanged W,rfl,?_,rfl,?_,tail,steps,only⟩
    · rw [hB]
      exact identity_sameInsertion_earlier (sect.2.2.2.1.trans pick)
    · rw [hc]
      exact Eventually.of_forall fun _ => rfl
  let a := W.path.length
  have oldSteps : Z.instructions = W.instructions ++ [.restrict J.n] ++ tail := by rw [steps,sect.2.2.2.2]
  have oldLength : Z.path.length = a+1+tail.length := by
    have h := congrArg List.length oldSteps
    simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] at h
    exact h
  have oldlt : a < Z.path.length := by omega
  have hlen := whole.length_eq
  have length : I.path.length = Z.path.length+skip := by
    rw [List.length_drop] at hlen
    omega
  have newlt : a < (I.path.drop skip).length := by rw [← hlen]; exact oldlt
  have atU : a+skip < I.path.length := by omega
  let U := I.atStep (a+skip)
  let K := I.atStep (a+skip+1)
  have oldBefore : Z.path[a].before = W := by
    have eq : Z.atStep a = Z.path[a].before := by simp [Endpoint.atStep,List.getElem?_eq_getElem oldlt]
    exact eq.symm.trans (sect.2.2.2.1.trans pick).atStep_length
  have newBefore : (I.path.drop skip)[a].before = U := by
    change (I.path.drop skip)[a].before = I.atStep (a+skip)
    simp only [List.getElem_drop,Nat.add_comm skip a]
    simp [Endpoint.atStep,List.getElem?_eq_getElem atU]
  have pair : ∃ (g : Retention Z.path[a].before (I.path.drop skip)[a].before) (u : ℕ → ℕ),
      g.SameStage u ∧ B.retention.sameInsertion g ∧
        g.step Z.path[a].instruction (I.path.drop skip)[a].instruction ∧ g.Closed u := by
    obtain ⟨g,u,st,ins,stp,_,_,_,_,cl⟩ := whole.get oldlt newlt
    exact ⟨g,u,st,ins,stp,cl⟩
  rw [oldBefore,newBefore] at pair
  obtain ⟨q,t,stage,ins,matched,qclosed⟩ := pair
  have oldInstr : Z.instructions[a]? = some (.restrict J.n) := by
    rw [oldSteps,List.append_assoc,List.getElem?_append_right (by simp [a,Endpoint.instructions])]
    rw [show a-W.instructions.length = 0 by simp [a,Endpoint.instructions]]
    rfl
  have oldInstr' : Z.path[a].instruction = .restrict J.n := by
    simpa only [Endpoint.instructions,List.getElem?_map,List.getElem?_eq_getElem oldlt,Option.map_some,Option.some.injEq] using oldInstr
  rw [oldInstr'] at matched
  obtain ⟨b,newInstr⟩ := q.step_restriction matched
  have newAt : I.instructions[a+skip]? = some (.restrict b) := by
    simpa only [Endpoint.instructions,List.getElem?_map,List.getElem?_eq_getElem atU,Option.map_some,List.getElem_drop,Nat.add_comm skip a] using congrArg some newInstr
  have beforeU : U.Earlier I := I.atStep_earlier _
  have beforeK : K.Earlier I := I.atStep_earlier _
  have secInstr : K.instructions = U.instructions ++ [.restrict b] := by
    rw [I.atStep_instructions (by omega : a+skip+1 ≤ I.path.length),I.atStep_instructions atU.le,List.take_succ_eq_append_getElem]
    · rw [(List.getElem?_eq_some_iff.mp newAt).2]
    · simpa only [Endpoint.instructions,List.length_map] using atU
  let sec := SectionOf.of_restriction (I.atStep_mono (Nat.le_succ (a+skip)) (by omega)) secInstr
  have oldArity : (q.ordinary (Fin.cast sect.1.symm (Fin.last J.n))).val = K.n := by
    have actual := matched
    rw [newInstr] at actual
    rcases actual with h | h | h | h | h | h | h | h
    · obtain ⟨_,bad,_⟩ := h; cases bad
    · obtain ⟨_,_,_,_,bad,_,_⟩ := h; cases bad
    · obtain ⟨_,_,bad,_⟩ := h; cases bad
    · obtain ⟨l,l',eq,_,hl,hl',position⟩ := h
      obtain rfl := Instruction.restrict.inj hl
      obtain rfl := Instruction.restrict.inj hl'
      have dim := sec.2.2.2.2
      rw [secInstr] at dim
      have arity := Instruction.restrict.inj (List.singleton_inj.mp (List.append_cancel_left dim))
      rw [← arity]
      exact position
    · obtain ⟨_,_,_,_,_,_,_,_,_,bad,_,_⟩ := h; cases bad
    · obtain ⟨_,_,_,_,bad,_,_,_⟩ := h; cases bad
    · cases h.1
    · cases h.1
  have clock := stage.ancestor_clock (Closed.sameStage closed) (sect.2.2.2.1.trans pick) (sec.2.2.2.1.trans beforeK)
  let rest := I.instructions.drop K.path.length
  have lenK : K.path.length = a+skip+1 := I.atStep_path_length (by omega)
  have restSteps : I.instructions = K.instructions ++ rest := by
    rw [← beforeK.instructions_eq]
    exact (List.take_append_drop K.path.length I.instructions).symm
  have receipts : B.retention.StageReceipts skip :=
    whole.imp fun _ _ ⟨g',u',st',ins',stp',_⟩ => ⟨g',u',st',ins',stp'⟩
  have names : W.d = U.d := by
    have counts := receipts.count_of_selections front a
    have e : Z.atStep a = W := (sect.2.2.2.1.trans pick).atStep_length
    rw [← e]
    exact counts
  refine ⟨U,K,beforeK,q,t,sec,stage,qclosed,names,ins,oldArity,clock,rest,restSteps,?_⟩
  intro instr hi
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hi
  have atNew : I.instructions[K.path.length+j]? = some instr := by
    change (I.instructions.drop K.path.length)[j]? = some instr at hj
    simpa only [List.getElem?_drop,Nat.add_comm] using hj
  have jlt : K.path.length+j < I.path.length := by
    have h := (List.getElem?_eq_some_iff.mp atNew).1
    simpa only [Endpoint.instructions,List.length_map] using h
  let l := a+1+j
  have llt : l < Z.path.length := by dsimp [l]; omega
  have nextlt : l < (I.path.drop skip).length := by rw [← hlen]; exact llt
  obtain ⟨q',t',_,_,pair',_⟩ := whole.get llt nextlt
  have oldSelect : Z.instructions[l]? = some .select := by
    have index : l = W.instructions.length+1+j := by simp [l,a,Endpoint.instructions]
    rw [index,oldSteps,List.getElem?_append_right (by simp)]
    rw [show W.instructions.length+1+j-(W.instructions ++ [Instruction.restrict J.n]).length = j by simp]
    exact (List.getElem?_eq_some_iff (l := tail)).mpr ⟨by dsimp [l] at llt; omega,only _ (List.getElem_mem _)⟩
  have oldSelect' : Z.path[l].instruction = .select := by
    simpa only [Endpoint.instructions,List.getElem?_map,List.getElem?_eq_getElem llt,Option.map_some,Option.some.injEq] using oldSelect
  change q'.step Z.path[l].instruction (I.path.drop skip)[l].instruction at pair'
  rw [oldSelect'] at pair'
  have newSelect := q'.step_select pair'
  have idx : K.path.length+j = l+skip := by rw [lenK]; dsimp [l]; omega
  rw [idx,Endpoint.instructions,List.getElem?_map,List.getElem?_eq_getElem (by omega : l+skip < I.path.length),Option.map_some,Option.some.injEq] at atNew
  simp only [List.getElem_drop,Nat.add_comm skip l] at newSelect
  exact atNew.symm.trans newSelect

#print axioms Closed.sameStage
#print axioms Segment.RetestsStagesPlain.section_parent

end Hilbert16.CleanRoom.Retention
