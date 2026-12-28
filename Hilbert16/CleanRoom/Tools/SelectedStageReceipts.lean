import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedRetentionStage
/-! # Retaining the matched steps of a selected chronological template -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D J : Endpoint source} {p : Retention E D} {q : Retention E J}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A new template has the same matched stage comparisons if every
paired stage before its instruction is a selected copy with the same
root input and node embedding. Its final stage may have separately
corrected references. -/
theorem StageReceipts.selectedTemplate {skip : ℕ} (receipt : p.StageReceipts skip)
    (length : J.path.length = E.path.length+1)
    (list : J.instructions.drop 1 = D.instructions.drop skip)
    (dimension : J.n = D.n) (node : HEq q.node p.node) (free : HEq q.free p.free)
    (copies : ∀ a < E.path.length, ∃ s : ℕ → ℕ, StrictMono s ∧
      (D.atStep (a+skip)).SelectedFields (J.atStep (a+1)) s ∧
      HEq (J.atStep (a+1)).input (D.atStep (a+skip)).input ∧
      HEq (J.atStep (a+1)).oldNode (D.atStep (a+skip)).oldNode) : q.StageReceipts 1 := by
  have pairs := List.forall₂_iff_get.mp receipt
  apply List.forall₂_iff_get.mpr
  refine ⟨by rw [List.length_drop,length,Nat.add_sub_cancel],?_⟩
  intro a ha hc
  have hb : a < (D.path.drop skip).length := pairs.1 ▸ ha
  let old := E.path[a]'ha
  let mid := (D.path.drop skip)[a]'hb
  let new := (J.path.drop 1)[a]'hc
  obtain ⟨g,t,stage,ins,step⟩ := pairs.2 a ha hb
  have getMid : D.path[a+skip]? = some mid := by
    rw [Nat.add_comm a skip,← List.getElem?_drop,List.getElem?_eq_getElem hb]
  have getNew : J.path[a+1]? = some new := by
    rw [Nat.add_comm a 1,← List.getElem?_drop,List.getElem?_eq_getElem hc]
  have midEq : D.atStep (a+skip) = mid.before := by simp [Endpoint.atStep,getMid]
  have newEq : J.atStep (a+1) = new.before := by simp [Endpoint.atStep,getNew]
  obtain ⟨s,hs,sel,root,oldNode⟩ := copies a ha
  rw [midEq,newEq] at sel root oldNode
  obtain ⟨g',node',free',_,_,same,pass,steps⟩ := stage.selectedCopy sel hs root oldNode
  have size : new.before.n = mid.before.n := by
    have read {U V : Endpoint source} (h : U.SelectedFields V s) : V.n = U.n := by
      obtain ⟨_,H,rfl,_,_,_⟩ := h
      rfl
    exact read sel
  have ins' : q.sameInsertion g' :=
    ⟨node'.trans (ins.1.trans node.symm),free'.trans (ins.2.1.trans free.symm),pass ins.2.2.1,
      by rw [size,dimension]; exact ins.2.2.2⟩
  have readMid : D.instructions[a+skip]? = some mid.instruction := by
    rw [Endpoint.instructions,List.getElem?_map,getMid]
    rfl
  have readNew : J.instructions[a+1]? = some new.instruction := by
    rw [Endpoint.instructions,List.getElem?_map,getNew]
    rfl
  have eq := congrArg (fun l : List Instruction => l[a]?) list
  rw [List.getElem?_drop,List.getElem?_drop,Nat.add_comm 1 a,Nat.add_comm skip a,readNew,readMid] at eq
  have instr : new.instruction = mid.instruction := Option.some.inj eq
  refine ⟨g',t ∘ s,same,ins',(steps _ _).mpr ?_⟩
  change g.step old.instruction new.instruction
  change g.step old.instruction mid.instruction at step
  rw [instr]
  exact step

#print axioms StageReceipts.selectedTemplate

end Hilbert16.CleanRoom.Retention
