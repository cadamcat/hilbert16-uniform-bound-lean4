import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CoalescedSelectedHistory
import Hilbert16.CleanRoom.Tools.CoalescedSelectionTemplate
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RootInputPrefix
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistorySuffix
import Hilbert16.CleanRoom.Tools.SelectedRootInputs
/-! # The common clock at every stage of a selected history

A selection made before the chronological suffix restricts all its
later stages to the chosen completed reference clock. The individual
stage may have a further selection due to the mandatory store tails.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Root times determine the exact clock of a selected copy. -/
theorem SelectedFields.root_times {D E : Endpoint source} {s : ℕ → ℕ} (h : D.SelectedFields E s) :
    E.index = D.index ∘ s := by
  obtain ⟨B,H,rfl,_,_,clock⟩ := h
  exact clock

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a replay with a coalesced initial selection every intermediate
anchor is selected from the prescribed final reference clock. -/
theorem coalesced_reference_clock_of_initial_selections (U : Endpoint source) (skip : ℕ)
    (le : skip ≤ U.path.length) (selected : ∀ a < skip, U.instructions[a]? = some .select)
    (t : ℕ → ℕ) (ht : StrictMono t) :
    ∃ (J : Endpoint source) (v : ℕ → ℕ), StrictMono v ∧ J.first = U.first ∧
      J.instructions = [.select] ++ U.instructions.drop skip ∧
      U.SelectedFields J (t ∘ v) ∧ HEq J.input U.input ∧ HEq J.oldNode U.oldNode ∧
      ∀ a ≤ U.path.length-skip, ∃ r : ℕ → ℕ, StrictMono r ∧
        (U.atStep (a+skip)).SelectedFields (J.atStep (a+1))
          ((U.atStep (a+skip)).indexAt U (U.atStep_earlier (a+skip)) ∘ t ∘ r) ∧
        HEq (J.atStep (a+1)).input (U.atStep (a+skip)).input ∧
        HEq (J.atStep (a+1)).oldNode (U.atStep (a+skip)).oldNode ∧
        HEq ((J.atStep (a+1)).inputAt J (J.atStep_earlier (a+1)))
          ((U.atStep (a+skip)).inputAt U (U.atStep_earlier (a+skip))) := by
  let Q := U.atStep skip
  let h : Q.Earlier U := U.atStep_earlier skip
  have qLen : Q.path.length = skip := U.atStep_path_length le
  obtain ⟨K,base,len,list,sel,root,node⟩ := U.coalesced_selection_template_of_initial_selections skip le selected t ht
  obtain ⟨J,g,v,hv,final,steps,map,_,stages⟩ := h.replay_selected_with_all_maps t ht sel
  have finalList : J.instructions = [.select] ++ U.instructions.drop skip := by
    rw [steps,list,qLen]
  have jLen : J.path.length = U.path.length-skip+1 := by
    have eq := congrArg List.length finalList
    simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton,List.length_drop] at eq
    omega
  have root' := h.selected_root_input g sel final root map
  have node' := g.root_node.trans (node.trans h.root_node.symm)
  refine ⟨J,v,hv,g.first_eq_RestrictionAncestorFields.symm.trans base,finalList,final,root',node',?_⟩
  intro a ha
  have ha' : a ≤ (U.instructions.drop Q.path.length).length := by
    rw [qLen,List.length_drop,Endpoint.instructions,List.length_map]
    exact ha
  have stage := stages a ha'
  rw [qLen,len,Nat.add_comm skip a,Nat.add_comm 1 a] at stage
  obtain ⟨s,hs,cur,oldSuffix,newSuffix,suffixMap,old,new,input⟩ := stage
  have rootCur := old.selected_root_input new sel cur root input
  have nodeCur := new.root_node.trans (node.trans old.root_node.symm)
  have mapCur : HEq ((J.atStep (a+1)).inputAt J (J.atStep_earlier (a+1)))
      ((U.atStep (a+skip)).inputAt U (U.atStep_earlier (a+skip))) := suffixMap
  let D := U.atStep (a+skip)
  let E := J.atStep (a+1)
  have before : K.Earlier E := g.atStep_after (by rw [list]; simp) (by omega)
  let r := K.indexAt E before
  have time : E.index = U.index ∘ t ∘ r := by
    rw [before.index_eq,sel.root_times]
    change (Q.index ∘ (Q.indexAt U h ∘ t)) ∘ r = U.index ∘ t ∘ r
    rw [h.index_eq]
    rfl
  have same : s = D.indexAt U (U.atStep_earlier (a+skip)) ∘ t ∘ r := by
    funext j
    apply D.history.strict.injective
    have read := congrFun time j
    rw [cur.root_times,(U.atStep_earlier (a+skip)).index_eq] at read
    exact read
  exact ⟨r,indexAt_strictMono before,same ▸ cur,rootCur,nodeCur,mapCur⟩

#print axioms SelectedFields.root_times
theorem coalesced_reference_clock (U : Endpoint source) (skip : ℕ) (bound : skip ≤ 1)
    (le : skip ≤ U.path.length)
    (selected : skip = 1 → U.instructions[0]? = some .select)
    (t : ℕ → ℕ) (ht : StrictMono t) :
    ∃ (J : Endpoint source) (v : ℕ → ℕ), StrictMono v ∧ J.first = U.first ∧
      J.instructions = [.select] ++ U.instructions.drop skip ∧
      U.SelectedFields J (t ∘ v) ∧ HEq J.input U.input ∧ HEq J.oldNode U.oldNode ∧
      ∀ a ≤ U.path.length-skip, ∃ r : ℕ → ℕ, StrictMono r ∧
        (U.atStep (a+skip)).SelectedFields (J.atStep (a+1))
          ((U.atStep (a+skip)).indexAt U (U.atStep_earlier (a+skip)) ∘ t ∘ r) ∧
        HEq (J.atStep (a+1)).input (U.atStep (a+skip)).input ∧
        HEq (J.atStep (a+1)).oldNode (U.atStep (a+skip)).oldNode ∧
        HEq ((J.atStep (a+1)).inputAt J (J.atStep_earlier (a+1)))
          ((U.atStep (a+skip)).inputAt U (U.atStep_earlier (a+skip))) := by
  refine U.coalesced_reference_clock_of_initial_selections skip le ?_ t ht
  intro a ha
  have zero : a = 0 := by omega
  subst a
  exact selected (by omega)

#print axioms coalesced_reference_clock_of_initial_selections
#print axioms coalesced_reference_clock

end Hilbert16.CleanRoom.Endpoint
