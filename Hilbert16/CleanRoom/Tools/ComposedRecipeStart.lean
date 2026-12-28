import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CoalescedReferenceClock
import Hilbert16.CleanRoom.Tools.ComposedRecipeReceipts
import Hilbert16.CleanRoom.Tools.ComposedRetainedStages
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedRetentionStage
import Hilbert16.CleanRoom.Tools.SelectedStageReceipts
/-! # The initial chart after two retained retests

Coalesce the initial reference selections on the matched primitive,
then replay the same finite recipe on the new common clock.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source} {p : Retention E D} {q : Retention D J}

private theorem step.select_right {i : Instruction} (h : p.step .select i) : i = .select := by
  rcases h with ⟨_,bad,_⟩ | ⟨_,_,_,_,bad,_,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,_,_,_,bad,_,_⟩ |
    ⟨_,_,_,_,_,_,_,_,_,bad,_,_⟩ | ⟨_,_,_,_,bad,_,_,_⟩ | ⟨_,ok⟩ | ⟨bad,_⟩ <;> try cases bad
  exact ok

/-- The extra starting selections of the two retests precede all
of their common matched operations. -/
theorem StageReceipts.initial_selections {a b : ℕ} (receipt : q.StageReceipts b)
    (old : ∀ i < a, D.instructions[i]? = some .select)
    (new : ∀ i < b, J.instructions[i]? = some .select) :
    ∀ i < b+a, J.instructions[i]? = some .select := by
  intro i hi
  by_cases small : i < b
  · exact new i small
  · let j := i-b
    have read := old j (by dsimp [j]; omega)
    have bound : j < D.path.length := by
      simpa only [Endpoint.instructions,List.length_map] using (List.getElem?_eq_some_iff.mp read).1
    obtain ⟨g,s,left,right,stage,ins,step,_,_,hl,hr⟩ := receipt.adjacent_instructions bound
    have eq : left = .select := Option.some.inj (hl.symm.trans read)
    subst left
    have pos : j+b = i := by dsimp [j]; omega
    rwa [pos,step.select_right] at hr

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- After coalescing any initial selections, the common primitive
and the selected matched operations give a complete chronological
start on the newly selected clock. -/
theorem StageReceipts.coalesced_start {skip : ℕ} (receipt : p.StageReceipts skip)
    {s : ℕ → ℕ} (stage : p.SameStage s) (pass : p.Passive)
    (selected : ∀ i < skip, D.instructions[i]? = some .select)
    (primitive : ∃ (g : Retention E.first D.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (t : ℕ → ℕ) (ht : StrictMono t) :
    ∃ (V : Endpoint source) (v : ℕ → ℕ) (q : Retention E V), StrictMono v ∧ V.first = D.first ∧
      D.SelectedFields V (t ∘ v) ∧ V.instructions = [.select] ++ D.instructions.drop skip ∧
      HEq q.node p.node ∧ HEq q.free p.free ∧ HEq q.ordinary p.ordinary ∧
      q.LiteralStart (s ∘ t ∘ v) ∧ q.chronological (s ∘ t ∘ v) := by
  have le : skip ≤ D.path.length := by
    by_contra! h
    have read := selected D.path.length h
    have lt := (List.getElem?_eq_some_iff.mp read).1
    simp only [Endpoint.instructions,List.length_map] at lt
    omega
  obtain ⟨V,v,hv,first,steps,sel,root,node,stages⟩ :=
    D.coalesced_reference_clock_of_initial_selections skip le selected t ht
  have length : V.path.length = E.path.length+1 := by
    have read := congrArg List.length steps
    simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton,List.length_drop] at read
    have same := receipt.length_eq
    rw [List.length_drop] at same
    omega
  have size : V.n = D.n := by obtain ⟨_,H,rfl,_,_,_⟩ := sel; rfl
  obtain ⟨q,qn,qf,qo,_,same,qpass,_⟩ := stage.selectedCopy sel (ht.comp hv) root node
  have drop : V.instructions.drop 1 = D.instructions.drop skip := by rw [steps]; rfl
  have matched := receipt.selectedTemplate length drop size qn qf (fun a ha => by
    have lt : a ≤ D.path.length-skip := by
      have read := receipt.length_eq
      rw [List.length_drop] at read
      omega
    obtain ⟨u,hu,fields,roots,nodes,_⟩ := stages a lt
    exact ⟨_,(Endpoint.indexAt_strictMono (D.atStep_earlier (a+skip))).comp (ht.comp hu),fields,roots,nodes⟩)
  obtain ⟨g,u,pg,ins⟩ := primitive
  have prim : ∃ (g' : Retention E.first V.first) (u' : ℕ → ℕ), g'.Primitive u' ∧ q.sameInsertion g' := by
    rw [first]
    exact ⟨g,u,pg,ins.1.trans qn.symm,ins.2.1.trans qf.symm,ins.2.2.1,by rw [size]; exact ins.2.2.2⟩
  obtain ⟨g',u',pg',ins'⟩ := prim
  have chron := matched.chronological_of_primitive same (qpass pass) le_rfl (fun _ => by rw [steps]; rfl) pg' ins'
  exact ⟨V,v,q,hv,first,sel,steps,qn,qf,qo,Or.inr ⟨chron,same.formulas,same.leading,g',u',pg',ins'⟩,chron⟩

/-- The two retests give a single chronological start after a
cofinal selection of their actual final chart. -/
theorem chronological.compose_reselected {s t : ℕ → ℕ} (old : p.chronological s) (new : q.chronological t)
    (primitive : ∃ (g : Retention E.first J.first) (u : ℕ → ℕ), g.Primitive u ∧ (p.compose q).sameInsertion g)
    (a : ℕ → ℕ) (ha : StrictMono a) :
    ∃ (V : Endpoint source) (v : ℕ → ℕ) (r : Retention E V), StrictMono v ∧ V.first = J.first ∧
      J.SelectedFields V (a ∘ v) ∧ HEq r.node (p.compose q).node ∧ HEq r.free (p.compose q).free ∧
      HEq r.ordinary (p.compose q).ordinary ∧ r.LiteralStart ((s ∘ t) ∘ a ∘ v) ∧
      r.chronological ((s ∘ t) ∘ a ∘ v) := by
  obtain ⟨i,hi,selI,first⟩ := old.stageReceipts
  obtain ⟨j,hj,selJ,second⟩ := new.stageReceipts
  have initial {U : Endpoint source} {n : ℕ} (bound : n ≤ 1) (sel : n = 1 → U.instructions[0]? = some .select) :
      ∀ k < n, U.instructions[k]? = some .select := by
    intro k hk
    have zero : k = 0 := by omega
    subst k
    exact sel (by omega)
  have both := second.initial_selections (initial hi selI) (initial hj selJ)
  obtain ⟨V,v,r,hv,base,fields,_,node,free,ordinary,starts,chron⟩ :=
    (first.compose second).coalesced_start (old.1.compose new.1) (p.compose_passive q old.2.1 new.2.1)
      both primitive a ha
  exact ⟨V,v,r,hv,base,fields,node,free,ordinary,starts,chron⟩

#print axioms StageReceipts.initial_selections
#print axioms StageReceipts.coalesced_start
#print axioms chronological.compose_reselected

end Hilbert16.CleanRoom.Retention
