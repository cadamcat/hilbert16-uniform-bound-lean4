import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SelectionPosition
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionThrough
import Hilbert16.CleanRoom.Tools.RootInputPrefix
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # One primitive selection for a retested chronological list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- An initial string of selections changes only the anchor clock. -/
theorem initial_selection_fields (I : Endpoint source) (skip : ℕ) (le : skip ≤ I.path.length)
    (select : ∀ a < skip, I.instructions[a]? = some .select) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (I.atStep 0).SelectedFields (I.atStep skip) t ∧
      HEq (I.atStep skip).input (I.atStep 0).input ∧ HEq (I.atStep skip).oldNode (I.atStep 0).oldNode := by
  induction skip with
  | zero =>
    let J := I.atStep 0
    exact ⟨id,strictMono_id,⟨J.anchors,J.history,rfl,rfl,rfl,rfl⟩,HEq.rfl,HEq.rfl⟩
  | succ a ih =>
    obtain ⟨t,ht,old,input,node⟩ := ih (by omega) (fun j hj => select j (by omega))
    obtain ⟨u,hu,eq⟩ := I.each_selection a .select (select a (by omega)) rfl
    have next : (I.atStep a).SelectedFields (I.atStep (a+1)) u := by
      rw [← eq]
      exact selectedFields_select _ u hu
    have nextInput : HEq (I.atStep (a+1)).input (I.atStep a).input := by rw [← eq]; rfl
    have nextNode : HEq (I.atStep (a+1)).oldNode (I.atStep a).oldNode := by rw [← eq]; rfl
    exact ⟨t ∘ u,ht.comp hu,old.trans next,nextInput.trans input,nextNode.trans node⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A new selected replay need use only one selection at the primitive.
If the old retest already omitted an initial selection, compose its
clock with the new selected clock instead of appending another step. -/
theorem coalesced_selection_template_of_initial_selections (I : Endpoint source) (skip : ℕ)
    (le : skip ≤ I.path.length) (selected : ∀ a < skip, I.instructions[a]? = some .select)
    (t : ℕ → ℕ) (ht : StrictMono t) :
    ∃ J : Endpoint source, J.first = I.first ∧ J.path.length = 1 ∧ J.instructions = [.select] ∧
      (I.atStep skip).SelectedFields J ((I.atStep skip).indexAt I (I.atStep_earlier skip) ∘ t) ∧
      HEq J.input (I.atStep skip).input ∧ HEq J.oldNode (I.atStep skip).oldNode := by
  let F := I.atStep 0
  have Flen : F.path.length = 0 := I.atStep_path_length (Nat.zero_le _)
  have empty : F.instructions = [] := List.length_eq_zero_iff.mp (by simpa [Endpoint.instructions] using Flen)
  let U := I.atStep skip
  let v := U.indexAt I (I.atStep_earlier skip) ∘ t
  have hv : StrictMono v := (Endpoint.indexAt_strictMono (I.atStep_earlier skip)).comp ht
  have build (s : ℕ → ℕ) (hs : StrictMono s) :
      ∃ J : Endpoint source, J.first = I.first ∧ J.path.length = 1 ∧ J.instructions = [.select] ∧
        F.SelectedFields J s ∧ HEq J.input F.input ∧ HEq J.oldNode F.oldNode := by
    let J := (F.history.subsequence s hs).endpoint
    let earlier : F.Earlier J := F.history.subsequence_earlier s hs
    have instructions : J.instructions = [.select] := by
      have eq : J.instructions = F.instructions ++ [.select] := F.history.subsequence_instructions s hs
      rwa [empty,List.nil_append] at eq
    have len : J.path.length = 1 := by
      have eq := congrArg List.length instructions
      simpa only [Endpoint.instructions,List.length_map,List.length_singleton] using eq
    have input : HEq J.input F.input := by
      have read : F.inputAt J earlier = id := F.history.subsequence_inputAt s hs earlier
      rw [earlier.root_input,read,Function.comp_id]
    exact ⟨J,earlier.first_eq_RestrictionAncestorFields.symm.trans (I.atStep_earlier 0).first_eq_RestrictionAncestorFields,len,instructions,
      selectedFields_select F s hs,input,earlier.root_node⟩
  obtain ⟨s,hs,old,oldInput,oldNode⟩ := I.initial_selection_fields skip le selected
  obtain ⟨J,base,len,list,receipt,input,node⟩ := build (s ∘ v) (hs.comp hv)
  exact ⟨J,base,len,list,old.cancel receipt,input.trans oldInput.symm,node.trans oldNode.symm⟩

/-- The selected replay convention permits at most one initial
selection between successive matched charts. -/
theorem coalesced_selection_template (I : Endpoint source) (skip : ℕ) (bound : skip ≤ 1)
    (selected : skip = 1 → I.instructions[0]? = some .select)
    (t : ℕ → ℕ) (ht : StrictMono t) :
    ∃ J : Endpoint source, J.first = I.first ∧ J.path.length = 1 ∧ J.instructions = [.select] ∧
      (I.atStep skip).SelectedFields J ((I.atStep skip).indexAt I (I.atStep_earlier skip) ∘ t) ∧
      HEq J.input (I.atStep skip).input ∧ HEq J.oldNode (I.atStep skip).oldNode := by
  have le : skip ≤ I.path.length := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with rfl | rfl
    · exact Nat.zero_le _
    · have lt := (List.getElem?_eq_some_iff.mp (selected rfl)).1
      exact Nat.succ_le_of_lt (by simpa only [Endpoint.instructions,List.length_map] using lt)
  refine I.coalesced_selection_template_of_initial_selections skip le ?_ t ht
  intro a ha
  have zero : a = 0 := by omega
  subst a
  exact selected (by omega)

#print axioms initial_selection_fields
#print axioms coalesced_selection_template_of_initial_selections
#print axioms coalesced_selection_template

end Hilbert16.CleanRoom.Endpoint
