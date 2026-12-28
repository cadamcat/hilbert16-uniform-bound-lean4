import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CoalescedSelectionTemplate
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RootInputPrefix
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistorySuffix
import Hilbert16.CleanRoom.Tools.SelectedRootInputs
/-! # Replaying the selected chronological list with one primitive selection -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Coalescing the initial selection leaves the whole selected
chronological suffix intact. Each matched position retains its
literal fields, its root map and its node embedding. -/
theorem coalesced_selected_history (U : Endpoint source) (skip : ℕ) (bound : skip ≤ 1)
    (le : skip ≤ U.path.length)
    (selected : skip = 1 → U.instructions[0]? = some .select)
    (t : ℕ → ℕ) (ht : StrictMono t) :
    ∃ (J : Endpoint source) (v : ℕ → ℕ), StrictMono v ∧ J.first = U.first ∧
      J.instructions = [.select] ++ U.instructions.drop skip ∧
      U.SelectedFields J (t ∘ v) ∧ HEq J.input U.input ∧ HEq J.oldNode U.oldNode ∧
      ∀ a ≤ U.path.length-skip, ∃ s : ℕ → ℕ, StrictMono s ∧
        (U.atStep (a+skip)).SelectedFields (J.atStep (a+1)) s ∧
        HEq (J.atStep (a+1)).input (U.atStep (a+skip)).input ∧
        HEq (J.atStep (a+1)).oldNode (U.atStep (a+skip)).oldNode := by
  let Q := U.atStep skip
  let h : Q.Earlier U := U.atStep_earlier skip
  have qLen : Q.path.length = skip := U.atStep_path_length le
  obtain ⟨K,base,len,list,sel,root,node⟩ := U.coalesced_selection_template skip bound selected t ht
  obtain ⟨J,g,v,hv,final,steps,map,_,stages⟩ := h.replay_selected_with_all_maps t ht sel
  have finalList : J.instructions = [.select] ++ U.instructions.drop skip := by
    rw [steps,list,qLen]
  have root' := h.selected_root_input g sel final root map
  have node' := g.root_node.trans (node.trans h.root_node.symm)
  refine ⟨J,v,hv,g.first_eq_RestrictionAncestorFields.symm.trans base,finalList,final,root',node',?_⟩
  intro a ha
  have ha' : a ≤ (U.instructions.drop Q.path.length).length := by
    rw [qLen,List.length_drop,Endpoint.instructions,List.length_map]
    exact ha
  obtain ⟨s,hs,cur,_,_,_,old,new,input⟩ := stages a ha'
  have rootCur := old.selected_root_input new sel cur root input
  have nodeCur := new.root_node.trans (node.trans old.root_node.symm)
  rw [qLen,len,Nat.add_comm skip a,Nat.add_comm 1 a] at cur rootCur nodeCur
  exact ⟨s,hs,cur,rootCur,nodeCur⟩

#print axioms coalesced_selected_history

end Hilbert16.CleanRoom.Endpoint
