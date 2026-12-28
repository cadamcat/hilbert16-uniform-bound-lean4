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
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.MarkedSelectionExpansion
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryDrop
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistorySuffix
/-! # The corresponding actual fields after omitting extra selections -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I I' E U V : Endpoint source}

private theorem heq_comp {α β γ α' β' γ' : Type} {f : β → γ} {f' : β' → γ'}
    {g : α → β} {g' : α' → β'} (ha : α=α') (hb : β=β') (hc : γ=γ')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ∘ g) (f' ∘ g') := by
  subst α'; subst β'; subst γ'
  rw [eq_of_heq hf,eq_of_heq hg]

private theorem select_only_follows (tail : List Instruction)
    (all : ∀ i ∈ tail, i = .select) (j : InputPlace) : Follows Instruction.keeps tail j j := by
  induction tail with
  | nil => rfl
  | cons i tail ih =>
    obtain rfl := all i List.mem_cons_self
    exact ⟨j,rfl,ih (fun i hi => all i (List.mem_cons_of_mem _ hi))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The input map of any string of actual selection instructions is
literally the identity on the common independent coordinates. -/
theorem Earlier.select_only_input (h : U.Earlier V) (tail : List Instruction)
    (steps : V.instructions = U.instructions ++ tail) (all : ∀ i ∈ tail, i = .select) :
    HEq (U.inputAt V h) (@id (Space (U.n+U.k))) := by
  obtain ⟨B,H,rfl,_,_,_⟩ := h.select_only_receipt tail steps all
  have maps := H.endpoint.retained_suffixes U h
  rw [steps,List.drop_left] at maps
  obtain ⟨_,_,read⟩ := maps
  apply heq_of_eq
  funext x j
  have eq := (read (InputPlace.ofIndex j) (InputPlace.ofIndex j) (select_only_follows tail all _) (InputPlace.valid_index j)).2 x
  rwa [InputPlace.read_index,InputPlace.read_index] at eq

private theorem selection_comp {U V E : Endpoint source} (middle : U.Earlier V) (q : V.Earlier E)
    {s : ℕ → ℕ} (selected : U.SelectedFields V s)
    (identity : HEq (U.inputAt V middle) (@id (Space (U.n+U.k)))) :
    HEq (U.inputAt E (middle.trans q)) (V.inputAt E q) := by
  obtain ⟨B,H,rfl,_,_,_⟩ := selected
  rw [Endpoint.inputAt_trans middle q,eq_of_heq identity]
  rfl

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The specified additional selections are absorbed into the chosen
initial clock. Each marked chronological stage has the same literal
new fields as its selected predecessor in the expanded history. -/
theorem Earlier.replay_drop_marked (h : I.Earlier E) (old new : List Instruction) (pos : ℕ → ℕ)
    (expanded : MarkedExpansion old new pos) (list : E.instructions = I.instructions ++ new)
    (t : ℕ → ℕ) (ht : StrictMono t) (start : I.SelectedFields I' (I.indexAt E h ∘ t)) :
    ∃ (E' : Endpoint source) (g : I'.Earlier E') (v : ℕ → ℕ), StrictMono v ∧
      E.SelectedFields E' (t ∘ v) ∧ E'.instructions = I'.instructions ++ old ∧
      HEq (I'.inputAt E' g) (I.inputAt E h) ∧ I'.indexAt E' g = v ∧
      ∀ j ≤ old.length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (I.path.length+pos j)).SelectedFields (E'.atStep (I'.path.length+j)) s := by
  induction expanded generalizing E I' t with
  | nil =>
    have len : E.path.length = I.path.length := by simpa [Endpoint.instructions] using congrArg List.length list
    have eq : E = I := by rw [← E.atStep_length,len,h.atStep_length]
    subst E
    rw [Endpoint.indexAt_refl,Function.id_comp] at start
    refine ⟨I',Or.inl rfl,id,strictMono_id,?_,by simp,?_,I'.indexAt_refl _,?_⟩
    · simpa only [Function.comp_id] using start
    · rw [Endpoint.inputAt_refl,Endpoint.inputAt_refl]
      obtain ⟨_,H,rfl,_,_,_⟩ := start
      rfl
    · intro j hj
      obtain rfl : j=0 := by simp at hj; exact hj
      change ∃ s, StrictMono s ∧ (I.atStep I.path.length).SelectedFields (I'.atStep I'.path.length) s
      rw [I.atStep_length,I'.atStep_length]
      exact ⟨t,ht,start⟩
  | @snoc old new pos exp extra select i ih =>
    obtain ⟨U,p,q,steps,one,leaf,_⟩ := h.lastOfSuffix (new ++ extra) i (by simpa only [List.append_assoc] using list)
    let j := I.path.length+new.length
    have lenU : U.path.length = j+extra.length := by
      simpa only [Endpoint.instructions,List.length_map,List.length_append,j,Nat.add_assoc] using congrArg List.length steps
    let V := U.atStep j
    have before : I.Earlier V := p.atStep_after (by simp [j,Endpoint.instructions]) (by omega)
    let middle : V.Earlier U := U.atStep_earlier j
    have lenV : V.path.length = j := U.atStep_path_length (by omega)
    have listV : V.instructions = I.instructions ++ new := by
      rw [U.atStep_instructions (by omega),steps,← List.append_assoc]
      rw [show j = (I.instructions ++ new).length by simp [j,Endpoint.instructions],List.take_left]
    have listMiddle : U.instructions = V.instructions ++ extra := by
      rw [listV,steps,List.append_assoc]
    have selected := middle.select_only_receipt extra listMiddle select
    have identity := middle.select_only_input extra listMiddle select
    let t₀ := V.indexAt E (middle.trans q) ∘ t
    have ht₀ := (Endpoint.indexAt_strictMono (middle.trans q)).comp ht
    have base : I.SelectedFields I' (I.indexAt V before ∘ t₀) := by
      rw [show I.indexAt E h = I.indexAt V before ∘ V.indexAt E (middle.trans q) from
        Endpoint.indexAt_trans before (middle.trans q)] at start
      exact start
    obtain ⟨V',g,v,hv,ref,list',maps,tick,stages⟩ := ih before listV t₀ ht₀ base
    have align : V.SelectedFields V' (V.indexAt U middle ∘ (U.indexAt E q ∘ (t ∘ v))) := by
      change V.SelectedFields V' (t₀ ∘ v) at ref
      rw [show t₀ ∘ v = V.indexAt U middle ∘ (U.indexAt E q ∘ (t ∘ v)) by
        unfold t₀; rw [Endpoint.indexAt_trans middle q]; rfl] at ref
      exact ref
    have ready : U.SelectedFields V' (U.indexAt E q ∘ (t ∘ v)) := selected.cancel align
    obtain ⟨E',g',w,hw,final,list'',maps',tick'⟩ := leaf q (t ∘ v) (ht.comp hv) V' ready
    have oldMap := selection_comp middle q selected identity
    refine ⟨E',g.trans g',v ∘ w,hv.comp hw,final,?_,?_,?_,?_⟩
    · rw [list'',list',List.append_assoc]
    · rw [Endpoint.inputAt_trans g g',show I.inputAt E h = I.inputAt V before ∘ V.inputAt E (middle.trans q) from
        Endpoint.inputAt_trans before (middle.trans q)]
      exact heq_comp final.space_eq.symm ref.space_eq.symm start.space_eq.symm maps (maps'.trans oldMap.symm)
    · rw [Endpoint.indexAt_trans g g',tick,tick']
    · intro a ha
      by_cases small : a ≤ old.length
      · have mark := exp.bound small
        have prevLen : V'.path.length = I'.path.length + old.length := by
          simpa only [Endpoint.instructions,List.length_map,List.length_append] using congrArg List.length list'
        have oldStage : E.atStep (I.path.length + (if a ≤ old.length then pos a else (new ++ extra ++ [i]).length)) =
            V.atStep (I.path.length + pos a) := by
          rw [if_pos small]
          exact (middle.trans q).atStep_le (by rw [lenV]; omega)
        have newStage : E'.atStep (I'.path.length+a) = V'.atStep (I'.path.length+a) :=
          g'.atStep_le (by rw [prevLen]; omega)
        rw [oldStage,newStage]
        exact stages a small
      · obtain rfl : a=old.length+1 := by simp only [List.length_append,List.length_singleton] at ha; omega
        have oldLen : E.path.length = I.path.length + (new ++ extra ++ [i]).length := by
          simpa only [Endpoint.instructions,List.length_map,List.length_append] using congrArg List.length list
        have newLen : E'.path.length = I'.path.length + (old.length+1) := by
          have eq := congrArg List.length list''
          simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] at eq
          have prev := congrArg List.length list'
          simp only [Endpoint.instructions,List.length_map,List.length_append] at prev
          omega
        simp only [if_neg (by omega : ¬ old.length+1 ≤ old.length),← oldLen,← newLen,Endpoint.atStep_length]
        exact ⟨t ∘ v ∘ w,ht.comp (hv.comp hw),final⟩

#print axioms Earlier.select_only_input
#print axioms Earlier.replay_drop_marked

end Hilbert16.CleanRoom.Endpoint
