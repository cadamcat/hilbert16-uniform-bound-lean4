import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.SelectedHistoryIdentity
import Hilbert16.CleanRoom.Tools.SelectedHistoryMove
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistorySolve
import Hilbert16.CleanRoom.Transport
/-! # Exact replay of the finite suffix on a selected start -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- Every actual chronological instruction is reproducible on a
selected copy of its literal field list. -/
theorem each_selected_step (E : Endpoint source) : E.EachStep SelectedStep := by
  rcases E with ⟨Tag,M,K,N,d,G,c,Y,B,⟨free,H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f adm ok pos can ih =>
    exact ih.append (.absorb f) id (fun a => a + (Stage.store_tail Y B f ok r can).choose) rfl
      (fun _ => (StageHistory.mk free H).selected_store f adm ok pos can)
  | move H M ok points ih =>
    exact ih.append M.instruction (M.input _) id rfl (fun _ => (StageHistory.mk free H).selected_move M ok points)
  | @implicit _ _ _ _ b u Y B H idx r reg ok s hs along ih =>
    exact ih.append (.solve b u idx) ((Stage.solveWithRaws Y B idx r reg).get ok).input s rfl
      (fun _ => (StageHistory.mk free H).selected_implicit idx reg ok s hs along)
  | adjust H offset small fixed ok ih =>
    exact ih.append .adjust id id rfl (fun _ => (StageHistory.mk free H).selected_adjust offset small fixed ok)
  | narrow H U W cut inside ih =>
    exact ih.append (.narrow U W) id id rfl (fun _ => (StageHistory.mk free H).selected_narrow U W cut inside)
  | subsequence H s hs ih =>
    exact ih.append .select id s rfl (fun _ => (StageHistory.mk free H).selected_subsequence s hs)

variable {I I' E U V : Endpoint source}

theorem SelectedFields.space_eq {t : ℕ → ℕ} (h : SelectedFields U V t) : Space (U.n+U.k) = Space (V.n+V.k) := by
  obtain ⟨_,H,rfl,_,_,_⟩ := h
  rfl

private theorem heq_comp {α β γ α' β' γ' : Type} {f : β → γ} {f' : β' → γ'}
    {g : α → β} {g' : α' → β'} (ha : α=α') (hb : β=β') (hc : γ=γ')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ∘ g) (f' ∘ g') := by
  subst α'; subst β'; subst γ'
  rw [eq_of_heq hf,eq_of_heq hg]

private theorem heq_id {α β : Type} (eq : α=β) : HEq (@id α) (@id β) := by subst β; rfl

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A new initial history whose points select the old completed
clock admits the whole old instruction suffix, on the very same
fields at every stage. Both the total input map and all individual
selected stage receipts are retained. The final index is the extra
selection due to the finite number of mandatory store tails. -/
theorem Earlier.replay_selected_with_all_maps (h : I.Earlier E) (t : ℕ → ℕ) (ht : StrictMono t)
    (start : I.SelectedFields I' (I.indexAt E h ∘ t)) :
    ∃ (E' : Endpoint source) (g : I'.Earlier E') (v : ℕ → ℕ), StrictMono v ∧
      E.SelectedFields E' (t ∘ v) ∧
      E'.instructions = I'.instructions ++ E.instructions.drop I.path.length ∧
      HEq (I'.inputAt E' g) (I.inputAt E h) ∧ I'.indexAt E' g = v ∧
      ∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (I.path.length+j)).SelectedFields (E'.atStep (I'.path.length+j)) s ∧
          ∃ (old : (E.atStep (I.path.length+j)).Earlier E) (new : (E'.atStep (I'.path.length+j)).Earlier E'),
            HEq ((E'.atStep (I'.path.length+j)).inputAt E' new) ((E.atStep (I.path.length+j)).inputAt E old) ∧
            ∃ (p : I.Earlier (E.atStep (I.path.length+j))) (q : I'.Earlier (E'.atStep (I'.path.length+j))),
              HEq (I'.inputAt _ q) (I.inputAt _ p) := by
  let tail := E.instructions.drop I.path.length
  have le : I.path.length ≤ E.path.length := by
    have read := congrArg List.length h.instructions_eq
    simp only [List.length_take,Endpoint.instructions,List.length_map] at read
    omega
  have length : E.path.length = I.path.length + tail.length := by
    simp [tail,Endpoint.instructions]
    omega
  let old (j : ℕ) := E.atStep (I.path.length+j)
  have prior (j : ℕ) (hj : j ≤ tail.length) : I.Earlier (old j) :=
    h.atStep_after (by simp [Endpoint.instructions]) (by omega)
  let after := fun j => E.atStep_earlier (I.path.length+j)
  have run (j : ℕ) (hj : j ≤ tail.length) :
      ∃ (V' : Endpoint source) (g : I'.Earlier V') (v : ℕ → ℕ), StrictMono v ∧
        (old j).SelectedFields V' ((old j).indexAt E (after j) ∘ (t ∘ v)) ∧
        V'.instructions = I'.instructions ++ tail.take j ∧
        HEq (I'.inputAt V' g) (I.inputAt (old j) (prior j hj)) ∧ I'.indexAt V' g = v ∧
        ∀ a ≤ j, ∃ s : ℕ → ℕ, StrictMono s ∧ (old a).SelectedFields (V'.atStep (I'.path.length+a)) s ∧
          ∃ (p : (old a).Earlier (old j)) (q : (V'.atStep (I'.path.length+a)).Earlier V'),
            HEq ((V'.atStep (I'.path.length+a)).inputAt V' q) ((old a).inputAt (old j) p) ∧
            ∃ (p' : I.Earlier (old a)) (q' : I'.Earlier (V'.atStep (I'.path.length+a))),
              HEq (I'.inputAt _ q') (I.inputAt _ p') := by
    induction j with
    | zero =>
      have eq : old 0 = I := by change E.atStep I.path.length = I; exact h.atStep_length
      have baseSel {U : Endpoint source} (eq : U=I) (hU : U.Earlier E) :
          U.SelectedFields I' (U.indexAt E hU ∘ (t ∘ id)) := by
        subst U
        simpa only [Function.comp_id] using start
      have selected := baseSel eq (after 0)
      refine ⟨I',Or.inl rfl,id,strictMono_id,selected,by simp,?_,I'.indexAt_refl _,?_⟩
      · rw [Endpoint.inputAt_refl]
        have oldMap {U : Endpoint source} (eq : U=I) (hU : I.Earlier U) :
            HEq (I.inputAt U hU) (@id (Space (I.n+I.k))) := by
          subst U
          rw [Endpoint.inputAt_refl]
        exact (heq_id start.space_eq.symm).trans (oldMap eq (prior 0 hj)).symm
      · intro a ha
        obtain rfl : a=0 := by omega
        change ∃ s, StrictMono s ∧ (old 0).SelectedFields (I'.atStep I'.path.length) s ∧
          ∃ (p : (old 0).Earlier (old 0)) (q : (I'.atStep I'.path.length).Earlier I'),
            HEq ((I'.atStep I'.path.length).inputAt I' q) ((old 0).inputAt (old 0) p) ∧
              ∃ (p' : I.Earlier (old 0)) (q' : I'.Earlier (I'.atStep I'.path.length)),
                HEq (I'.inputAt _ q') (I.inputAt _ p')
        rw [I'.atStep_length]
        refine ⟨_,(Endpoint.indexAt_strictMono (after 0)).comp (ht.comp strictMono_id),selected,Or.inl rfl,Or.inl rfl,?_,prior 0 hj,Or.inl rfl,?_⟩
        · rw [Endpoint.inputAt_refl,Endpoint.inputAt_refl]
          exact heq_id selected.space_eq.symm
        · rw [Endpoint.inputAt_refl]
          have oldMap {U : Endpoint source} (eq : U=I) (hU : I.Earlier U) :
              HEq (I.inputAt U hU) (@id (Space (I.n+I.k))) := by
            subst U
            rw [Endpoint.inputAt_refl]
          exact (heq_id start.space_eq.symm).trans (oldMap eq (prior 0 hj)).symm
    | succ j ih =>
      have hj' : j < tail.length := by omega
      let i := tail[j]
      have readTail : tail[j]? = some i := List.getElem?_eq_getElem hj'
      have read : E.instructions[I.path.length+j]? = some i := by
        simpa only [tail,List.getElem?_drop,Nat.add_comm] using readTail
      have step : (old j).Earlier (old (j+1)) := Endpoint.EachStep.earlier E _ _ read
      have replay := E.each_selected_step _ _ read
      obtain ⟨V',g,v,hv,sel,list,maps,tick,stages⟩ := ih (by omega)
      have rel : (old j).SelectedFields V' ((old j).indexAt (old (j+1)) step ∘
          ((old (j+1)).indexAt E (after (j+1)) ∘ (t ∘ v))) := by
        have eq : (old j).indexAt E (after j) = (old j).indexAt (old (j+1)) step ∘
            (old (j+1)).indexAt E (after (j+1)) := Endpoint.indexAt_trans step (after (j+1))
        rw [eq] at sel
        exact sel
      obtain ⟨W',g',u,hu,sel',list',maps',tick'⟩ := replay step _
        ((Endpoint.indexAt_strictMono (after (j+1))).comp (ht.comp hv)) V' rel
      let g'' := g.trans g'
      have totalMap : HEq (I'.inputAt W' g'') (I.inputAt (old (j+1)) (prior (j+1) hj)) := by
        rw [Endpoint.inputAt_trans g g',show I.inputAt (old (j+1)) (prior (j+1) hj) =
          I.inputAt (old j) (prior j (by omega)) ∘ (old j).inputAt (old (j+1)) step from
          Endpoint.inputAt_trans (prior j (by omega)) step]
        exact heq_comp sel'.space_eq.symm sel.space_eq.symm start.space_eq.symm maps maps'
      refine ⟨W',g'',v ∘ u,hv.comp hu,sel',?_,totalMap,?_,?_⟩
      · rw [list',list,List.take_succ,readTail,Option.toList_some,List.append_assoc]
      · rw [Endpoint.indexAt_trans g g',tick,tick']
      · intro a ha
        have len : V'.path.length = I'.path.length+j := by
          have eq := congrArg List.length list
          simpa [Endpoint.instructions,List.length_take, min_eq_left (show j ≤ tail.length by omega)] using eq
        by_cases le : a ≤ j
        · obtain ⟨s,hs,receipt,oldSuffix,newSuffix,suffixMap,prefixReceipt⟩ := stages a le
          obtain ⟨oldPrefix,newPrefix,prefixMap⟩ := prefixReceipt
          rw [g'.atStep_le (by rw [len]; omega)]
          refine ⟨s,hs,receipt,oldSuffix.trans step,newSuffix.trans g',?_,oldPrefix,newPrefix,prefixMap⟩
          rw [Endpoint.inputAt_trans newSuffix g',Endpoint.inputAt_trans oldSuffix step]
          exact heq_comp sel'.space_eq.symm sel.space_eq.symm receipt.space_eq.symm suffixMap maps'
        · obtain rfl : a=j+1 := by omega
          have len' : W'.path.length = I'.path.length+(j+1) := by
            have eq := congrArg List.length list'
            simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] at eq
            omega
          rw [← len',W'.atStep_length]
          refine ⟨_,(Endpoint.indexAt_strictMono (after (j+1))).comp (ht.comp (hv.comp hu)),sel',Or.inl rfl,Or.inl rfl,?_,prior (j+1) hj,g'',totalMap⟩
          rw [Endpoint.inputAt_refl,Endpoint.inputAt_refl]
          exact heq_id sel'.space_eq.symm
  obtain ⟨E',g,v,hv,sel,list,maps,tick,stages⟩ := run tail.length le_rfl
  have eq : old tail.length = E := by change E.atStep (I.path.length+tail.length) = E; rw [← length,E.atStep_length]
  refine ⟨E',g,v,hv,?_,?_,?_,tick,?_⟩
  · have finalSel {U : Endpoint source} (eq : U=E) (hU : U.Earlier E)
        (receipt : U.SelectedFields E' (U.indexAt E hU ∘ (t ∘ v))) : E.SelectedFields E' (t ∘ v) := by
      subst U
      rwa [Endpoint.indexAt_refl,Function.id_comp] at receipt
    exact finalSel eq (after tail.length) sel
  · rwa [List.take_length] at list
  · have finalMap {U : Endpoint source} (eq : U=E) (hU : I.Earlier U)
        (read : HEq (I'.inputAt E' g) (I.inputAt U hU)) : HEq (I'.inputAt E' g) (I.inputAt E h) := by
      subst U
      exact read
    exact finalMap eq (prior tail.length le_rfl) maps
  · intro j hj
    obtain ⟨s,hs,receipt,oldSuffix,newSuffix,suffixMap,prefixReceipt⟩ := stages j hj
    have transfer {W : Endpoint source} (eq : W=E)
        (oldSuffix : (old j).Earlier W)
        (map : HEq ((E'.atStep (I'.path.length+j)).inputAt E' newSuffix) ((old j).inputAt W oldSuffix)) :
        ∃ (p : (old j).Earlier E), HEq ((E'.atStep (I'.path.length+j)).inputAt E' newSuffix) ((old j).inputAt E p) := by
      subst W
      exact ⟨oldSuffix,map⟩
    obtain ⟨oldSuffix,map⟩ := transfer eq oldSuffix suffixMap
    exact ⟨s,hs,receipt,oldSuffix,newSuffix,map,prefixReceipt⟩

/-- A new initial history whose points select the old completed
clock admits the whole old instruction suffix, on the very same
fields at every stage. Both the total input map and all individual
selected stage receipts are retained. The final index is the extra
selection due to the finite number of mandatory store tails. -/
theorem Earlier.replay_selected_with_suffix_maps (h : I.Earlier E) (t : ℕ → ℕ) (ht : StrictMono t)
    (start : I.SelectedFields I' (I.indexAt E h ∘ t)) :
    ∃ (E' : Endpoint source) (g : I'.Earlier E') (v : ℕ → ℕ), StrictMono v ∧
      E.SelectedFields E' (t ∘ v) ∧
      E'.instructions = I'.instructions ++ E.instructions.drop I.path.length ∧
      HEq (I'.inputAt E' g) (I.inputAt E h) ∧ I'.indexAt E' g = v ∧
      ∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (I.path.length+j)).SelectedFields (E'.atStep (I'.path.length+j)) s ∧
          ∃ (old : (E.atStep (I.path.length+j)).Earlier E) (new : (E'.atStep (I'.path.length+j)).Earlier E'),
            HEq ((E'.atStep (I'.path.length+j)).inputAt E' new) ((E.atStep (I.path.length+j)).inputAt E old) := by
  obtain ⟨E',g,v,hv,sel,list,maps,tick,stages⟩ := h.replay_selected_with_all_maps t ht start
  refine ⟨E',g,v,hv,sel,list,maps,tick,fun j hj => ?_⟩
  obtain ⟨s,hs,receipt,oldSuffix,newSuffix,map,_⟩ := stages j hj
  exact ⟨s,hs,receipt,oldSuffix,newSuffix,map⟩

/-- The selected replay retains its earlier field and total input
receipts, without requiring the individual suffix maps. -/
theorem Earlier.replay_selected (h : I.Earlier E) (t : ℕ → ℕ) (ht : StrictMono t)
    (start : I.SelectedFields I' (I.indexAt E h ∘ t)) :
    ∃ (E' : Endpoint source) (g : I'.Earlier E') (v : ℕ → ℕ), StrictMono v ∧
      E.SelectedFields E' (t ∘ v) ∧
      E'.instructions = I'.instructions ++ E.instructions.drop I.path.length ∧
      HEq (I'.inputAt E' g) (I.inputAt E h) ∧ I'.indexAt E' g = v ∧
      ∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (I.path.length+j)).SelectedFields (E'.atStep (I'.path.length+j)) s := by
  obtain ⟨E',g,v,hv,sel,list,maps,tick,stages⟩ := h.replay_selected_with_suffix_maps t ht start
  refine ⟨E',g,v,hv,sel,list,maps,tick,fun j hj => ?_⟩
  obtain ⟨s,hs,receipt,_⟩ := stages j hj
  exact ⟨s,hs,receipt⟩

#print axioms each_selected_step
#print axioms Earlier.replay_selected_with_all_maps
#print axioms Earlier.replay_selected_with_suffix_maps
#print axioms Earlier.replay_selected

end Hilbert16.CleanRoom.Endpoint
