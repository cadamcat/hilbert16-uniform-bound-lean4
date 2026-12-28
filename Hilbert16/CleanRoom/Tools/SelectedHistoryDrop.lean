import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SelectionPosition
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistorySuffix
/-! # Absorbing designated selections into the initial clock -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Certain selection instructions can be absorbed into the initial
clock while the literal order of every remaining instruction is kept. -/
inductive SelectDrop : List Instruction → List Instruction → Prop
  | nil : SelectDrop [] []
  | keep {old new : List Instruction} (h : SelectDrop old new) (i : Instruction) :
      SelectDrop (old ++ [i]) (new ++ [i])
  | discard {old new : List Instruction} (h : SelectDrop old new) : SelectDrop old (new ++ [.select])

private theorem heq_comp {α β γ α' β' γ' : Type} {f : β → γ} {f' : β' → γ'}
    {g : α → β} {g' : α' → β'} (ha : α=α') (hb : β=β') (hc : γ=γ')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ∘ g) (f' ∘ g') := by
  subst α'; subst β'; subst γ'
  rw [eq_of_heq hf,eq_of_heq hg]

variable {I I' E : Endpoint source}

/-- Split the last instruction from an actual suffix at its actual
preceding chronological endpoint. -/
theorem Earlier.lastOfSuffix (h : I.Earlier E) (steps : List Instruction) (i : Instruction)
    (list : E.instructions = I.instructions ++ steps ++ [i]) :
    ∃ (U : Endpoint source) (p : I.Earlier U) (q : U.Earlier E),
      U.instructions = I.instructions ++ steps ∧ E.instructions = U.instructions ++ [i] ∧
      SelectedStep U E i ∧ (i = .select → HEq (U.inputAt E q) (@id (Space (U.n+U.k)))) := by
  let j := I.path.length + steps.length
  have len : E.path.length = j+1 := by
    have read := congrArg List.length list
    simpa [Endpoint.instructions,j,List.length_append,Nat.add_assoc] using read
  let U := E.atStep j
  have p : I.Earlier U := h.atStep_after (by simp [j,Endpoint.instructions]) (by omega)
  let q := E.atStep_earlier j
  have readU : U.instructions = I.instructions ++ steps := by
    rw [E.atStep_instructions (by omega),list]
    change (I.instructions ++ steps ++ [i]).take j = I.instructions ++ steps
    rw [show j = (I.instructions ++ steps).length by simp [j,Endpoint.instructions],List.take_left]
  have here : E.instructions[j]? = some i := by
    rw [list,List.getElem?_append_right (by simp [j,Endpoint.instructions])]
    simp [j,Endpoint.instructions]
  have final : E.atStep (j+1) = E := by rw [← len,E.atStep_length]
  have leaf := E.each_selected_step j i here
  rw [final] at leaf
  refine ⟨U,p,q,readU,by rw [readU,list],leaf,?_⟩
  intro isSelect
  obtain ⟨s,hs,eq⟩ := E.each_selection j i here isSelect
  rw [final] at eq
  have map {V : Endpoint source} (eq : (U.history.subsequence s hs).endpoint = V) (q : U.Earlier V) :
      HEq (U.inputAt V q) (@id (Space (U.n+U.k))) := by
    subst V
    exact heq_of_eq (U.history.subsequence_inputAt s hs q)
  exact map eq q

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Selecting the completed clock at the initial stage allows any
finite designated set of intermediate selections to be omitted.
All remaining chronological instructions, final literal fields and
full input maps are preserved. -/
theorem Earlier.replay_drop_selections (h : I.Earlier E) (old new : List Instruction)
    (drop : SelectDrop old new) (list : E.instructions = I.instructions ++ new)
    (t : ℕ → ℕ) (ht : StrictMono t) (start : I.SelectedFields I' (I.indexAt E h ∘ t)) :
    ∃ (E' : Endpoint source) (g : I'.Earlier E') (v : ℕ → ℕ), StrictMono v ∧
      E.SelectedFields E' (t ∘ v) ∧ E'.instructions = I'.instructions ++ old ∧
      HEq (I'.inputAt E' g) (I.inputAt E h) ∧ I'.indexAt E' g = v := by
  induction drop generalizing E I' t with
  | nil =>
    have len : E.path.length = I.path.length := by simpa [Endpoint.instructions] using congrArg List.length list
    have eq : E = I := by rw [← E.atStep_length, len, h.atStep_length]
    subst E
    rw [Endpoint.indexAt_refl,Function.id_comp] at start
    refine ⟨I',Or.inl rfl,id,strictMono_id,?_,by simp,?_,I'.indexAt_refl _⟩
    · simpa only [Function.comp_id] using start
    · rw [Endpoint.inputAt_refl,Endpoint.inputAt_refl]
      obtain ⟨_,H,rfl,_,_,_⟩ := start
      rfl
  | @keep old new drop i ih =>
    obtain ⟨U,p,q,steps,one,leaf,identity⟩ := h.lastOfSuffix new i (by simpa only [List.append_assoc] using list)
    let t₀ := U.indexAt E q ∘ t
    have ht₀ := (Endpoint.indexAt_strictMono q).comp ht
    have base : I.SelectedFields I' (I.indexAt U p ∘ t₀) := by
      rwa [Endpoint.indexAt_trans p q] at start
    obtain ⟨U',g,v,hv,ref,list',maps,tick⟩ := ih p steps t₀ ht₀ base
    have ready : U.SelectedFields U' (U.indexAt E q ∘ (t ∘ v)) := ref
    obtain ⟨E',g',w,hw,final,list'',maps',tick'⟩ := leaf q (t ∘ v) (ht.comp hv) U' ready
    refine ⟨E',g.trans g',v ∘ w,hv.comp hw,final,?_,?_,?_⟩
    · rw [list'',list',List.append_assoc]
    · rw [Endpoint.inputAt_trans g g',Endpoint.inputAt_trans p q]
      exact heq_comp final.space_eq.symm ref.space_eq.symm start.space_eq.symm maps maps'
    · rw [Endpoint.indexAt_trans g g',tick,tick']
  | @discard old new drop ih =>
    obtain ⟨U,p,q,steps,one,leaf,identity⟩ := h.lastOfSuffix new .select (by simpa only [List.append_assoc] using list)
    let t₀ := U.indexAt E q ∘ t
    have ht₀ := (Endpoint.indexAt_strictMono q).comp ht
    have base : I.SelectedFields I' (I.indexAt U p ∘ t₀) := by
      rwa [Endpoint.indexAt_trans p q] at start
    obtain ⟨U',g,v,hv,ref,list',maps,tick⟩ := ih p steps t₀ ht₀ base
    have selected := q.select_only_receipt [.select] one (by intro i hi; simpa using hi)
    have final : E.SelectedFields U' (t ∘ v) := selected.cancel ref
    refine ⟨U',g,v,hv,final,list',?_,tick⟩
    have idMap := identity rfl
    obtain ⟨_,H,rfl,_,_,_⟩ := selected
    rw [Endpoint.inputAt_trans p q,eq_of_heq idMap,Function.comp_id]
    exact maps

#print axioms Earlier.lastOfSuffix
#print axioms Earlier.replay_drop_selections

end Hilbert16.CleanRoom.Endpoint
