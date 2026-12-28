import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Leading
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
import Hilbert16.CleanRoom.Tools.CompletedPairedCorrection
import Hilbert16.CleanRoom.Tools.CompletedRealRetainedComparison
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
import Hilbert16.CleanRoom.Tools.UnboundedSection
/-! # The corresponding parent before the retained zero section

The chronological retest of a projected center contains the actual
matching parent before its restriction. Its primitive test and
its selected reference clock are inherited from the whole matched
history. Source: `04-calculus.tex:1107–1144`,
`05-elimination.tex:233–245,383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W J Z I : Endpoint source} (p : Retention Z I) {s : ℕ → ℕ}

private theorem step_select {E D : Endpoint source} (p : Retention E D) {j : Instruction}
    (h : p.step .select j) : j = .select := by
  simpa [step] using h

private theorem step_restriction {E D : Endpoint source} (p : Retention E D) {a : ℕ} {j : Instruction}
    (h : p.step (.restrict a) j) : ∃ b, j = .restrict b := by
  rcases h with h | h | h | h | h | h | h | h
  · obtain ⟨_,bad,_⟩ := h; cases bad
  · obtain ⟨_,_,_,_,bad,_,_⟩ := h; cases bad
  · obtain ⟨_,_,bad,_⟩ := h; cases bad
  · obtain ⟨l,l',eq,_,_,hj,_⟩ := h; exact ⟨l',hj⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,bad,_,_⟩ := h; cases bad
  · obtain ⟨_,_,_,_,bad,_,_⟩ := h; cases bad
  · cases h.1
  · cases h.1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- Read the matching parent and its immediate section from the
actual retested history, retaining the original primitive receipt
and the exact matched prefix clock. -/
theorem physical_parent_before_section (chron : p.chronological s)
    (primitive : ∃ (g : Retention Z.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select) :
    ∃ (U K : Endpoint source) (before : K.Earlier I) (q : Retention W U) (t : ℕ → ℕ)
      (sec : SectionOf U K), q.LiteralStart t ∧ q.chronological t ∧
      (∃ (g : Retention W.first U.first) (u : ℕ → ℕ), g.Primitive u ∧ q.sameInsertion g) ∧ p.sameInsertion q ∧
      (q.ordinary (Fin.cast sect.1.symm (Fin.last J.n))).val = K.n ∧
      (∀ᶠ i in atTop, t (U.indexAt I (sec.2.2.2.1.trans before) i) =
        W.indexAt Z (sect.2.2.2.1.trans pick) (s i)) ∧
      p.AlongFree (fun x => q.project (U.inputAt I (sec.2.2.2.1.trans before) x) =
        W.inputAt Z (sect.2.2.2.1.trans pick) (p.project x)) ∧
      ∃ rest : List Instruction, I.instructions = K.instructions ++ rest ∧ ∀ i ∈ rest, i = .select := by
  obtain ⟨skip,bound,selected,receipt⟩ := chron.stageReceipts
  let a := W.path.length
  have oldSteps : Z.instructions = W.instructions ++ [.restrict J.n] ++ tail := by rw [steps,sect.2.2.2.2]
  have oldLength : Z.path.length = a+1+tail.length := by
    have h := congrArg List.length oldSteps
    simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] at h
    exact h
  have oldlt : a < Z.path.length := by omega
  have length : I.path.length = Z.path.length+skip := by
    have rel := receipt.length_eq
    rw [List.length_drop] at rel
    omega
  have newlt : a < (I.path.drop skip).length := by rw [← receipt.length_eq]; exact oldlt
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
  have pair := receipt.get oldlt newlt
  change ∃ (g : Retention Z.path[a].before (I.path.drop skip)[a].before) (u : ℕ → ℕ),
    g.SameStage u ∧ p.sameInsertion g ∧ g.step Z.path[a].instruction (I.path.drop skip)[a].instruction at pair
  rw [oldBefore,newBefore] at pair
  obtain ⟨q,t,stage,ins,matched⟩ := pair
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
  let sec := SectionOf.of_restrict (I.atStep_mono (Nat.le_succ (a+skip)) (by omega)) secInstr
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
  have lenU : U.path.length = W.path.length+skip := I.atStep_path_length atU.le
  have prefixReceipt := receipt.prefix (sect.2.2.2.1.trans pick) beforeU ins lenU
  have sel : skip = 1 → U.instructions[0]? = some .select := by
    intro h
    rw [← beforeU.instructions_eq,List.getElem?_take_of_lt (by omega : 0 < U.path.length)]
    exact selected h
  obtain ⟨g,u,prim,primitiveIns⟩ := primitive
  have qPrimitive : ∃ (g' : Retention W.first U.first) (u' : ℕ → ℕ), g'.Primitive u' ∧ q.sameInsertion g' := by
    rw [(sect.2.2.2.1.trans pick).first_eq_RestrictionAncestorFields,beforeU.first_eq_RestrictionAncestorFields]
    exact ⟨g,u,prim,primitiveIns.1.trans ins.1.symm,primitiveIns.2.1.trans ins.2.1.symm,
      primitiveIns.2.2.1,primitiveIns.2.2.2.trans ins.2.2.2.symm⟩
  obtain ⟨g',u',prim',ins'⟩ := qPrimitive
  have qchron := prefixReceipt.chronological_of_real_primitive stage ins.2.2.1 bound sel prim' ins'
  have start : q.LiteralStart t := Or.inr ⟨qchron,qchron.1.formulas,qchron.1.leading,g',u',prim',ins'⟩
  have clock := stage.ancestor_clock chron.1 (sect.2.2.2.1.trans pick) (sec.2.2.2.1.trans beforeK)
  have base := initial_real_matchesAlongFree prim primitiveIns bound selected
  have exactMaps := receipt.maps_along_endpoints length chron.2.1 (receipt.count_at bound selected) base oldlt.le
    (sect.2.2.2.1.trans pick).atStep_length.symm rfl (sect.2.2.2.1.trans pick) beforeU q ins
  let rest := I.instructions.drop K.path.length
  have lenK : K.path.length = a+skip+1 := I.atStep_path_length (by omega)
  have restSteps : I.instructions = K.instructions ++ rest := by
    rw [← beforeK.instructions_eq]
    exact (List.take_append_drop K.path.length I.instructions).symm
  refine ⟨U,K,beforeK,q,t,sec,start,qchron,⟨g',u',prim',ins'⟩,ins,oldArity,clock,exactMaps,rest,restSteps,?_⟩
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
  have nextlt : l < (I.path.drop skip).length := by rw [← receipt.length_eq]; exact llt
  obtain ⟨q',t',_,_,pair'⟩ := receipt.get llt nextlt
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

#print axioms physical_parent_before_section

end Hilbert16.CleanRoom.Retention
