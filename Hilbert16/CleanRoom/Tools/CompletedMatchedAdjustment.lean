import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CoalescedSelectedHistory
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedReferenceRetention
import Hilbert16.CleanRoom.Tools.ReplaceFinalAdjustment
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
import Hilbert16.CleanRoom.Tools.RootInputPrefix
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedStageReceipts
/-! # The completed references when the matched history ends in a correction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- When the matched initial history has a final correction, it can
be replaced by the correction to the completed references. A single
primitive selection accounts for all extra selections; every matched
instruction stays in its original position. -/
theorem completed_start_last_adjustment_with_history (B : Segment X I E) (hits : B.Hits)
    (chron : B.retention.chronological B.clock)
    (primitive : ∃ (g : Retention X.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ B.retention.sameInsertion g)
    (last : I.instructions[I.path.length-1]? = some .adjust)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (regime : RegimeAt I.field.core (B.atStart ∘ E.anchors.point ∘ t)) :
    ∃ (I' : Endpoint source) (v : ℕ → ℕ) (p : Retention X I'), StrictMono v ∧
      I.FieldsAt I' (B.atStart ∘ E.anchors.point ∘ (t ∘ v)) (I.indexAt E B.earlier ∘ (t ∘ v)) ∧
      p.LiteralStart (B.index ∘ (t ∘ v)) ∧
      HEq p.node B.retention.node ∧ HEq p.free B.retention.free ∧ HEq p.ordinary B.retention.ordinary ∧
      p.chronological (B.index ∘ (t ∘ v)) ∧ I'.first = I.first := by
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
  have positive : 0 < I.path.length := by
    have l := (List.getElem?_eq_some_iff.mp last).choose
    simp only [Endpoint.instructions,List.length_map] at l
    omega
  have oldPositive : 0 < X.path.length := by
    by_contra! h
    have one : skip = 1 := by omega
    have lenI : I.path.length = 1 := by omega
    rw [lenI] at last
    have eq := (selected one).symm.trans last
    cases eq
  let j := I.path.length-1
  let U := I.atStep j
  let h : U.Earlier I := I.atStep_earlier j
  have lenU : U.path.length = j := I.atStep_path_length (by dsimp [j]; omega)
  have next : j+1 = I.path.length := by dsimp [j]; omega
  have actual := I.each_actual j .adjust last
  change ActualStep U (I.atStep (j+1)) .adjust at actual
  rw [next,I.atStep_length] at actual
  have first : skip = 1 → U.instructions[0]? = some .select := by
    intro eq
    rw [← h.instructions_eq,List.getElem?_take_of_lt (by dsimp [j] at lenU; omega)]
    exact selected eq
  let t₀ := U.indexAt E (h.trans B.earlier) ∘ t
  have ht₀ : StrictMono t₀ := (Endpoint.indexAt_strictMono (h.trans B.earlier)).comp ht
  obtain ⟨J,v,hv,base,list,sel,root,node,stages⟩ := U.coalesced_selected_history skip bound
    (by dsimp [j] at lenU; omega) first t₀ ht₀
  let t' := t ∘ v
  have ht' : StrictMono t' := ht.comp hv
  have reg : RegimeAt I.field.core (I.inputAt E B.earlier ∘ E.anchors.point ∘ t') := by
    obtain ⟨W,read⟩ := regime
    exact ⟨reindex W v hv,congrArg (· ∘ v) read⟩
  obtain ⟨I',early,ref,newList,newRoot,newNode,oldList,oldRoot⟩ :=
    actual.replace_final_adjustment rfl h B.earlier t' ht' sel reg
  have root' : HEq I'.input I.input := newRoot.trans (root.trans oldRoot.symm)
  have node' : HEq I'.oldNode I.oldNode := newNode.trans (node.trans h.root_node.symm)
  obtain ⟨p,pnode,pfree,pord,stage,pass,forms,leading⟩ := B.completed_reference_stage hits chron primitive root' node' t' ht' ref
  have list' : I'.instructions = [.select] ++ I.instructions.drop skip := by
    rw [newList,list,oldList,List.drop_append_of_le_length (by simpa [Endpoint.instructions] using (show skip ≤ U.path.length by dsimp [j] at lenU; omega)),List.append_assoc]
  have sizeJ : J.path.length = X.path.length := by
    have eq := congrArg List.length list
    simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton,List.length_drop] at eq
    dsimp [j] at lenU
    omega
  have sizeI' : I'.path.length = X.path.length+1 := by
    have eq := congrArg List.length newList
    simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] at eq
    omega
  have listDrop : I'.instructions.drop 1 = I.instructions.drop skip := by rw [list']; rfl
  have dimension : I'.n = I.n := by
    obtain ⟨_,H,rfl,_,_,_⟩ := ref
    rfl
  have copy (a : ℕ) (ha : a < X.path.length) : ∃ s : ℕ → ℕ, StrictMono s ∧
      (I.atStep (a+skip)).SelectedFields (I'.atStep (a+1)) s ∧
      HEq (I'.atStep (a+1)).input (I.atStep (a+skip)).input ∧
      HEq (I'.atStep (a+1)).oldNode (I.atStep (a+skip)).oldNode := by
    have la : a ≤ U.path.length-skip := by dsimp [j] at lenU; omega
    obtain ⟨s,hs,cur,r,n⟩ := stages a la
    rw [← h.atStep_le (show a+skip ≤ U.path.length by dsimp [j] at lenU; omega),
      ← early.atStep_le (show a+1 ≤ J.path.length by omega)] at cur r n
    exact ⟨s,hs,cur,r,n⟩
  have receipt := receipts.selectedTemplate sizeI' listDrop dimension pnode pfree copy
  obtain ⟨g,u,prim,ins⟩ := primitive
  have gins : p.sameInsertion g := ⟨ins.1.trans pnode.symm,ins.2.1.trans pfree.symm,ins.2.2.1,
    by rw [dimension]; exact ins.2.2.2⟩
  have sameFirst : I'.first = I.first := early.first_eq_RestrictionAncestorFields.symm.trans (base.trans h.first_eq_RestrictionAncestorFields)
  have prim' : ∃ (g' : Retention X.first I'.first) (u' : ℕ → ℕ), g'.Primitive u' ∧ p.sameInsertion g' := by
    rw [sameFirst]
    exact ⟨g,u,prim,gins⟩
  obtain ⟨g',u',proof,ins'⟩ := prim'
  have chron' := receipt.chronological_of_primitive stage pass (by omega) (fun _ => by rw [list']; rfl) proof ins'
  exact ⟨I',v,p,hv,ref,Or.inr ⟨chron',forms,leading,g',u',proof,ins'⟩,pnode,pfree,pord,chron',sameFirst⟩


set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- When the matched initial history has a final correction, it can
be replaced by the correction to the completed references. A single
primitive selection accounts for all extra selections; every matched
instruction stays in its original position. -/
theorem completed_start_last_adjustment (B : Segment X I E) (hits : B.Hits)
    (chron : B.retention.chronological B.clock)
    (primitive : ∃ (g : Retention X.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ B.retention.sameInsertion g)
    (last : I.instructions[I.path.length-1]? = some .adjust)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (regime : RegimeAt I.field.core (B.atStart ∘ E.anchors.point ∘ t)) :
    ∃ (I' : Endpoint source) (v : ℕ → ℕ) (p : Retention X I'), StrictMono v ∧
      I.FieldsAt I' (B.atStart ∘ E.anchors.point ∘ (t ∘ v)) (I.indexAt E B.earlier ∘ (t ∘ v)) ∧
      p.LiteralStart (B.index ∘ (t ∘ v)) ∧
      HEq p.node B.retention.node ∧ HEq p.free B.retention.free ∧ HEq p.ordinary B.retention.ordinary := by
  obtain ⟨I',v,p,hv,ref,start,node,free,ordinary,_,_⟩ :=
    B.completed_start_last_adjustment_with_history hits chron primitive last t ht regime
  exact ⟨I',v,p,hv,ref,start,node,free,ordinary⟩

#print axioms completed_start_last_adjustment_with_history

#print axioms completed_start_last_adjustment

end Hilbert16.CleanRoom.Segment
