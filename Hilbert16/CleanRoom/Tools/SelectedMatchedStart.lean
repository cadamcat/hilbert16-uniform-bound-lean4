import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CoalescedSelectedHistory
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedRetentionStage
import Hilbert16.CleanRoom.Tools.SelectedStageReceipts
/-! # Selecting a matched start without a second unmatched instruction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I : Endpoint source} {p : Retention X I} {s : ℕ → ℕ}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A further selection of a matched start has an actual chronological
realization with one primitive selection. All retained comparisons and
the primitive receipt survive, and there is no second unmatched step. -/
theorem chronological.selectedStart_with_first (chron : p.chronological s)
    (primitive : ∃ (g : Retention X.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (t : ℕ → ℕ) (ht : StrictMono t) :
    ∃ (J : Endpoint source) (v : ℕ → ℕ) (q : Retention X J), StrictMono v ∧
      I.SelectedFields J (t ∘ v) ∧ q.LiteralStart (s ∘ t ∘ v) ∧
      HEq q.node p.node ∧ HEq q.free p.free ∧ HEq q.ordinary p.ordinary ∧
      HEq J.input I.input ∧ HEq J.oldNode I.oldNode ∧ J.first = I.first := by
  obtain ⟨skip,bound,selected,receipts⟩ := chron.stageReceipts
  have len : I.path.length = X.path.length+skip := by
    have eq := receipts.length_eq
    rw [List.length_drop] at eq
    by_cases small : skip ≤ I.path.length
    · omega
    · have h : skip = 1 := by omega
      have lt := (List.getElem?_eq_some_iff.mp (selected h)).choose
      simp [Endpoint.instructions] at lt
      omega
  obtain ⟨J,v,hv,base,list,sel,root,node,stages⟩ := I.coalesced_selected_history skip bound (by omega) selected t ht
  obtain ⟨q,qnode,qfree,qord,_,stage,pass,_⟩ := chron.1.selectedCopy sel (ht.comp hv) root node
  have qpass := pass chron.2.1
  have size : J.path.length = X.path.length+1 := by
    have eq := congrArg List.length list
    simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton,List.length_drop] at eq
    omega
  have drop : J.instructions.drop 1 = I.instructions.drop skip := by rw [list]; rfl
  have dim : J.n = I.n := by obtain ⟨_,H,rfl,_,_,_⟩ := sel; rfl
  have receipt := receipts.selectedTemplate size drop dim qnode qfree (fun a ha => stages a (by omega))
  obtain ⟨g,u,prim,ins⟩ := primitive
  have ins' : q.sameInsertion g := ⟨ins.1.trans qnode.symm,ins.2.1.trans qfree.symm,ins.2.2.1,
    by rw [dim]; exact ins.2.2.2⟩
  have prim' : ∃ (g' : Retention X.first J.first) (u' : ℕ → ℕ), g'.Primitive u' ∧ q.sameInsertion g' := by
    rw [base]
    exact ⟨g,u,prim,ins'⟩
  obtain ⟨g',u',proof,ins'⟩ := prim'
  have chron' := receipt.chronological_of_primitive stage qpass (by omega) (fun _ => by rw [list]; rfl) proof ins'
  exact ⟨J,v,q,hv,sel,Or.inr ⟨chron',stage.formulas,stage.leading,g',u',proof,ins'⟩,qnode,qfree,qord,root,node,base⟩


set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A further selection of a matched start has an actual chronological
realization with one primitive selection. All retained comparisons and
the primitive receipt survive, and there is no second unmatched step. -/
theorem chronological.selectedStart (chron : p.chronological s)
    (primitive : ∃ (g : Retention X.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (t : ℕ → ℕ) (ht : StrictMono t) :
    ∃ (J : Endpoint source) (v : ℕ → ℕ) (q : Retention X J), StrictMono v ∧
      I.SelectedFields J (t ∘ v) ∧ q.LiteralStart (s ∘ t ∘ v) ∧
      HEq q.node p.node ∧ HEq q.free p.free ∧ HEq q.ordinary p.ordinary ∧
      HEq J.input I.input ∧ HEq J.oldNode I.oldNode := by
  obtain ⟨J,v,q,hv,fields,start,node,free,ordinary,root,oldNode,_⟩ := chron.selectedStart_with_first primitive t ht
  exact ⟨J,v,q,hv,fields,start,node,free,ordinary,root,oldNode⟩

#print axioms chronological.selectedStart_with_first

#print axioms chronological.selectedStart

end Hilbert16.CleanRoom.Retention
