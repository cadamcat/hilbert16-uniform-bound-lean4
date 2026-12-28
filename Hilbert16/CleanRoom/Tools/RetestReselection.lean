import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CoalescedSelectedHistory
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedRetentionStage
import Hilbert16.CleanRoom.Tools.SelectedStageReceipts
/-! # Reusing the actual initial selection of a matched history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source} {p : Retention E D} {q : Retention E J}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Reusing an existing initial selection preserves the original
matched positions even when that selection was itself matched. -/
theorem StageReceipts.selectedTemplate_same_skip {skip : ℕ} (receipt : p.StageReceipts skip)
    (length : J.path.length = D.path.length)
    (list : J.instructions = D.instructions)
    (dimension : J.n = D.n) (node : HEq q.node p.node) (free : HEq q.free p.free)
    (copies : ∀ a < E.path.length, ∃ s : ℕ → ℕ, StrictMono s ∧
      (D.atStep (a+skip)).SelectedFields (J.atStep (a+skip)) s ∧
      HEq (J.atStep (a+skip)).input (D.atStep (a+skip)).input ∧
      HEq (J.atStep (a+skip)).oldNode (D.atStep (a+skip)).oldNode) : q.StageReceipts skip := by
  have pairs := List.forall₂_iff_get.mp receipt
  apply List.forall₂_iff_get.mpr
  refine ⟨pairs.1.trans (by simp [List.length_drop,length]),?_⟩
  intro a ha hc
  have hb : a < (D.path.drop skip).length := pairs.1 ▸ ha
  let old := E.path[a]'ha
  let mid := (D.path.drop skip)[a]'hb
  let new := (J.path.drop skip)[a]'hc
  obtain ⟨g,t,stage,ins,step⟩ := pairs.2 a ha hb
  have getMid : D.path[a+skip]? = some mid := by
    rw [Nat.add_comm a skip,← List.getElem?_drop,List.getElem?_eq_getElem hb]
  have getNew : J.path[a+skip]? = some new := by
    rw [Nat.add_comm a skip,← List.getElem?_drop,List.getElem?_eq_getElem hc]
  have midEq : D.atStep (a+skip) = mid.before := by simp [Endpoint.atStep,getMid]
  have newEq : J.atStep (a+skip) = new.before := by simp [Endpoint.atStep,getNew]
  obtain ⟨s,hs,sel,root,oldNode⟩ := copies a ha
  rw [midEq,newEq] at sel root oldNode
  obtain ⟨g',node',free',_,_,same,pass,steps⟩ := stage.selectedCopy sel hs root oldNode
  have size : new.before.n = mid.before.n := by
    have read {U V : Endpoint source} (h : U.SelectedFields V s) : V.n = U.n := by
      obtain ⟨W,H,rfl,_,_,_⟩ := h
      rfl
    exact read sel
  have ins' : q.sameInsertion g' :=
    ⟨node'.trans (ins.1.trans node.symm),free'.trans (ins.2.1.trans free.symm),pass ins.2.2.1,
      by rw [size,dimension]; exact ins.2.2.2⟩
  have readMid : D.instructions[a+skip]? = some mid.instruction := by
    rw [Endpoint.instructions,List.getElem?_map,getMid]
    rfl
  have readNew : J.instructions[a+skip]? = some new.instruction := by
    rw [Endpoint.instructions,List.getElem?_map,getNew]
    rfl
  have eq := congrArg (fun l : List Instruction => l[a+skip]?) list
  rw [readNew,readMid] at eq
  have instr : new.instruction = mid.instruction := Option.some.inj eq
  refine ⟨g',t ∘ s,same,ins',(steps _ _).mpr ?_⟩
  change g.step old.instruction new.instruction
  change g.step old.instruction mid.instruction at step
  rw [instr]
  exact step

variable {s : ℕ → ℕ}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A further selection of a matched chart whose first instruction
is already a selection can reuse that very instruction. The whole
literal list, its length and its original matched alignment are
preserved, as well as the actual primitive and reference clock. -/
theorem chronological.reselect_reuse_first (chron : p.chronological s)
    (primitive : ∃ (g : Retention E.first D.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (first : D.instructions[0]? = some .select) (t : ℕ → ℕ) (ht : StrictMono t) :
    ∃ (J : Endpoint source) (v : ℕ → ℕ) (q : Retention E J), StrictMono v ∧
      D.SelectedFields J (t ∘ v) ∧
      q.chronological (s ∘ t ∘ v) ∧ J.first = D.first ∧ J.instructions = D.instructions ∧
      HEq q.node p.node ∧ HEq q.free p.free ∧ HEq q.ordinary p.ordinary ∧
      HEq J.input D.input ∧ HEq J.oldNode D.oldNode ∧
      (∀ a ≤ D.path.length, ∃ t, (D.atStep a).SelectedFields (J.atStep a) t) := by
  obtain ⟨skip,bound,selected,receipts⟩ := chron.stageReceipts
  have positive : 1 ≤ D.path.length := by
    have := (List.getElem?_eq_some_iff.mp first).choose
    have h : 0 < D.path.length := by simpa [Endpoint.instructions] using this
    omega
  obtain ⟨J,v,hv,base,list,sel,root,node,stages⟩ :=
    D.coalesced_selected_history 1 le_rfl positive (fun _ => first) t ht
  have prefixList : D.instructions.take 1 = [.select] := by
    cases read : D.instructions with
    | nil => simp [read] at first
    | cons i l =>
      have eq : i = .select := by simpa [read] using first
      simp [eq]
  have list' : J.instructions = D.instructions := by rw [list,← prefixList,List.take_append_drop]
  have length : J.path.length = D.path.length := by
    simpa only [Endpoint.instructions,List.length_map] using congrArg List.length list'
  obtain ⟨q,qnode,qfree,qord,_,stage,pass,_⟩ := chron.1.selectedCopy sel (ht.comp hv) root node
  have qpass := pass chron.2.1
  have dim : J.n = D.n := by obtain ⟨_,H,rfl,_,_,_⟩ := sel; rfl
  have copies (a : ℕ) (ha : a < E.path.length) : ∃ u : ℕ → ℕ, StrictMono u ∧
      (D.atStep (a+skip)).SelectedFields (J.atStep (a+skip)) u ∧
      HEq (J.atStep (a+skip)).input (D.atStep (a+skip)).input ∧
      HEq (J.atStep (a+skip)).oldNode (D.atStep (a+skip)).oldNode := by
    by_cases zero : a+skip = 0
    · have eq : J.atStep 0 = D.atStep 0 := by rw [← J.first_eq_atStep,base,D.first_eq_atStep]
      rw [zero,eq]
      let V := D.atStep 0
      exact ⟨id,strictMono_id,⟨V.anchors,V.history,rfl,rfl,rfl,rfl⟩,HEq.rfl,HEq.rfl⟩
    · have len := receipts.length_eq
      rw [List.length_drop] at len
      have idx : a+skip-1 ≤ D.path.length-1 := by omega
      obtain ⟨u,hu,copy,r,n⟩ := stages (a+skip-1) idx
      rw [show a+skip-1+1 = a+skip by omega] at copy r n
      exact ⟨u,hu,copy,r,n⟩
  have receipt := receipts.selectedTemplate_same_skip length list' dim qnode qfree copies
  obtain ⟨g,u,prim,ins⟩ := primitive
  have ins' : q.sameInsertion g := ⟨ins.1.trans qnode.symm,ins.2.1.trans qfree.symm,ins.2.2.1,
    by rw [dim]; exact ins.2.2.2⟩
  have prim' : ∃ (g' : Retention E.first J.first) (u' : ℕ → ℕ), g'.Primitive u' ∧ q.sameInsertion g' := by
    rw [base]
    exact ⟨g,u,prim,ins'⟩
  obtain ⟨g',u',proof,ins'⟩ := prim'
  have chron' := receipt.chronological_of_primitive stage qpass bound (fun _ => by rwa [list']) proof ins'
  refine ⟨J,v,q,hv,sel,chron',base,list',qnode,qfree,qord,root,node,?_⟩
  intro a ha
  by_cases zero : a = 0
  · subst a
    have eq : J.atStep 0 = D.atStep 0 := by rw [← J.first_eq_atStep,base,D.first_eq_atStep]
    rw [eq]
    exact ⟨id,_,_,rfl,rfl,rfl,rfl⟩
  · obtain ⟨t,ht,copy,_,_⟩ := stages (a-1) (by omega)
    rw [show a-1+1=a by omega] at copy
    exact ⟨t,copy⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem chronological.reselect_with_first (chron : p.chronological s)
    (primitive : ∃ (g : Retention E.first D.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (t : ℕ → ℕ) (ht : StrictMono t) :
    ∃ (J : Endpoint source) (v : ℕ → ℕ) (q : Retention E J), StrictMono v ∧
      D.SelectedFields J (t ∘ v) ∧ q.chronological (s ∘ t ∘ v) ∧
      HEq q.node p.node ∧ HEq q.free p.free ∧ HEq q.ordinary p.ordinary ∧
      HEq J.input D.input ∧ HEq J.oldNode D.oldNode ∧ J.first = D.first ∧
      ∃ skip ≤ 1, (skip = 1 → D.instructions[0]? = some .select) ∧
        J.instructions = [.select] ++ D.instructions.drop skip ∧
        (∀ a ≤ D.path.length-skip, ∃ t, (D.atStep (a+skip)).SelectedFields (J.atStep (a+1)) t) := by
  obtain ⟨skip,bound,selected,receipts⟩ := chron.stageReceipts
  have len : D.path.length = E.path.length+skip := by
    have eq := receipts.length_eq
    rw [List.length_drop] at eq
    by_cases small : skip ≤ D.path.length
    · omega
    · have h : skip = 1 := by omega
      have lt := (List.getElem?_eq_some_iff.mp (selected h)).choose
      simp [Endpoint.instructions] at lt
      omega
  obtain ⟨J,v,hv,base,list,sel,root,node,stages⟩ := D.coalesced_selected_history skip bound (by omega) selected t ht
  obtain ⟨q,qnode,qfree,qord,_,stage,pass,_⟩ := chron.1.selectedCopy sel (ht.comp hv) root node
  have qpass := pass chron.2.1
  have size : J.path.length = E.path.length+1 := by
    have eq := congrArg List.length list
    simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton,List.length_drop] at eq
    omega
  have drop : J.instructions.drop 1 = D.instructions.drop skip := by rw [list]; rfl
  have dim : J.n = D.n := by obtain ⟨_,H,rfl,_,_,_⟩ := sel; rfl
  have receipt := receipts.selectedTemplate size drop dim qnode qfree (fun a ha => stages a (by omega))
  obtain ⟨g,u,prim,ins⟩ := primitive
  have ins' : q.sameInsertion g := ⟨ins.1.trans qnode.symm,ins.2.1.trans qfree.symm,ins.2.2.1,
    by rw [dim]; exact ins.2.2.2⟩
  have prim' : ∃ (g' : Retention E.first J.first) (u' : ℕ → ℕ), g'.Primitive u' ∧ q.sameInsertion g' := by
    rw [base]
    exact ⟨g,u,prim,ins'⟩
  obtain ⟨g',u',proof,ins'⟩ := prim'
  have chron' := receipt.chronological_of_primitive stage qpass (by omega) (fun _ => by rw [list]; rfl) proof ins'
  refine ⟨J,v,q,hv,sel,chron',qnode,qfree,qord,root,node,base,skip,bound,selected,list,?_⟩
  intro a ha
  obtain ⟨t,_,sel,_,_⟩ := stages a ha
  exact ⟨t,sel⟩


#print axioms chronological.reselect_with_first

#print axioms StageReceipts.selectedTemplate_same_skip
#print axioms chronological.reselect_reuse_first

end Hilbert16.CleanRoom.Retention
