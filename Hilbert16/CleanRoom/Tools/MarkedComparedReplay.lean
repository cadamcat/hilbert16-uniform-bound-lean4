import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ComparedHistorySolve
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.ComparedInputComposition
import Hilbert16.CleanRoom.Tools.MarkedSelectionExpansion
/-! # The corresponding actual fields at every retained boundary -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I I' E : Endpoint source}

private theorem heq_id {α β : Type} (eq : α=β) : HEq (@id α) (@id β) := by subst β; rfl

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A fresh corresponding start at the actual completed pullback
admits the whole old instruction suffix, on its own tested fields.
The literal list is preserved up to additional selections, all
completed independent inputs are exact on the further clock, and
relative input maps compose along every common admitted new regime. -/
theorem Earlier.replay_compared_marked (h : I.Earlier E)
    (stepsReplay : ∀ j i, I.path.length ≤ j → E.instructions[j]? = some i →
      ComparedStepAlong (E.atStep j) (E.atStep (j+1)) i) (t : ℕ → ℕ) (ht : StrictMono t)
    (regimes : ∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
      ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ t))
    (start : I.ComparedFieldsAt I' (I.inputAt E h ∘ E.anchors.point ∘ t) (I.indexAt E h ∘ t)) :
    ∃ (E' : Endpoint source) (g : I'.Earlier E') (v : ℕ → ℕ) (steps : List Instruction) (pos : ℕ → ℕ), StrictMono v ∧
      E.ComparedFieldsAt E' (E.anchors.point ∘ (t ∘ v)) (t ∘ v) ∧
      E'.instructions = I'.instructions ++ steps ∧ MarkedExpansion (E.instructions.drop I.path.length) steps pos ∧
      InputMapsAlong h g ∧ I'.indexAt E' g = v ∧
      ∀ j ≤ (E.instructions.drop I.path.length).length, ∃ (s : ℕ → ℕ), StrictMono s ∧
        let U := E.atStep (I.path.length+j)
        let x := U.inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s
        U.ComparedFieldsAt (E'.atStep (I'.path.length+pos j)) x (U.indexAt E (E.atStep_earlier _) ∘ s) ∧
        RegimeAt U.field.core x := by
  let tail := E.instructions.drop I.path.length
  have le : I.path.length ≤ E.path.length := by
    have read := congrArg List.length h.instructions_eq
    simp only [List.length_take,Endpoint.instructions,List.length_map] at read
    omega
  have length : E.path.length = I.path.length+tail.length := by
    simp [tail,Endpoint.instructions]
    omega
  let old (j : ℕ) := E.atStep (I.path.length+j)
  have prior (j : ℕ) (hj : j ≤ tail.length) : I.Earlier (old j) :=
    h.atStep_after (by simp [Endpoint.instructions]) (by omega)
  let after := fun j => E.atStep_earlier (I.path.length+j)
  have run (j : ℕ) (hj : j ≤ tail.length) :
      ∃ (V' : Endpoint source) (g : I'.Earlier V') (v : ℕ → ℕ) (steps : List Instruction) (pos : ℕ → ℕ), StrictMono v ∧
        (old j).ComparedFieldsAt V' ((old j).inputAt E (after j) ∘ E.anchors.point ∘ (t ∘ v))
          ((old j).indexAt E (after j) ∘ (t ∘ v)) ∧
        V'.instructions = I'.instructions ++ steps ∧ MarkedExpansion (tail.take j) steps pos ∧
        InputMapsAlong (prior j hj) g ∧ I'.indexAt V' g = v ∧
        ∀ a ≤ j, ∃ s : ℕ → ℕ, StrictMono s ∧
          (old a).ComparedFieldsAt (V'.atStep (I'.path.length+pos a))
            ((old a).inputAt E (after a) ∘ E.anchors.point ∘ s) ((old a).indexAt E (after a) ∘ s) ∧
          RegimeAt (old a).field.core ((old a).inputAt E (after a) ∘ E.anchors.point ∘ s) := by
    induction j with
    | zero =>
      have eq : old 0=I := by change E.atStep I.path.length=I; exact h.atStep_length
      have baseSel {U : Endpoint source} (eq : U=I) (hU : U.Earlier E) :
          U.ComparedFieldsAt I' (U.inputAt E hU ∘ E.anchors.point ∘ (t ∘ id)) (U.indexAt E hU ∘ (t ∘ id)) := by
        subst U
        simpa only [Function.comp_id] using start
      let g : I'.Earlier I' := Or.inl rfl
      have baseMap {U : Endpoint source} (eq : U=I) (hU : I.Earlier U) : InputMapsAlong hU g := by
        subst U
        apply InputMapsAlong.of_heq start.space_eq start.space_eq
        rw [Endpoint.inputAt_refl,Endpoint.inputAt_refl]
        exact heq_id start.space_eq
      refine ⟨I',g,id,[],fun _ => 0,strictMono_id,baseSel eq (after 0),by simp,.nil,baseMap eq (prior 0 hj),I'.indexAt_refl _,?_⟩
      intro a ha
      obtain rfl : a=0 := by omega
      change ∃ s, StrictMono s ∧ (old 0).ComparedFieldsAt (I'.atStep I'.path.length)
        ((old 0).inputAt E (after 0) ∘ E.anchors.point ∘ s) ((old 0).indexAt E (after 0) ∘ s) ∧
        RegimeAt (old 0).field.core ((old 0).inputAt E (after 0) ∘ E.anchors.point ∘ s)
      rw [I'.atStep_length]
      refine ⟨t ∘ id,ht.comp strictMono_id,baseSel eq (after 0),?_⟩
      simpa only [Function.comp_id] using regimes (I.path.length+0) (by omega)
    | succ j ih =>
      have hj' : j < tail.length := by omega
      let i := tail[j]
      have readTail : tail[j]? = some i := List.getElem?_eq_getElem hj'
      have read : E.instructions[I.path.length+j]? = some i := by
        simpa only [tail,List.getElem?_drop,Nat.add_comm] using readTail
      have step : (old j).Earlier (old (j+1)) := Endpoint.EachStep.earlier E _ _ read
      have replay := stepsReplay _ _ (by omega) read
      obtain ⟨V',g,v,steps,pos,hv,sel,list,expansion,maps,tick,stages⟩ := ih (by omega)
      obtain ⟨Q,pointQ⟩ := regimes (I.path.length+j+1) (by omega)
      obtain ⟨Q₀,pointQ₀⟩ := regimes (I.path.length+j) (by omega)
      let W := reindex Q v hv
      let W₀ := reindex Q₀ v hv
      have pointW : W.point = (old (j+1)).inputAt E (after (j+1)) ∘ E.anchors.point ∘ (t ∘ v) :=
        congrArg (· ∘ v) pointQ
      have pointW₀ : W₀.point = (old j).inputAt E (after j) ∘ E.anchors.point ∘ (t ∘ v) :=
        congrArg (· ∘ v) pointQ₀
      have relate : W₀.point = (old j).inputAt (old (j+1)) step ∘ W.point := by
        rw [pointW₀,pointW,Endpoint.inputAt_trans step (after (j+1))]
        rfl
      have timeEq : (old j).indexAt E (after j) = (old j).indexAt (old (j+1)) step ∘
            (old (j+1)).indexAt E (after (j+1)) := Endpoint.indexAt_trans step (after (j+1))
      have ref : (old j).ComparedFieldsAt V' W₀.point
          ((old j).indexAt (old (j+1)) step ∘ ((old (j+1)).indexAt E (after (j+1)) ∘ (t ∘ v))) := by
        rw [timeEq] at sel
        rw [pointW₀]
        exact sel
      obtain ⟨W',g',u,hu,sel',⟨extra,all,list'⟩,maps',tick'⟩ := replay step _ W W₀ relate V' ref
      rw [pointW] at sel'
      let g'' := g.trans g'
      have totalMap := maps.trans maps'
      let pos' := fun a => if a ≤ (tail.take j).length then pos a else (steps ++ extra ++ [i]).length
      refine ⟨W',g'',v ∘ u,steps ++ extra ++ [i],pos',hv.comp hu,sel',?_,?_,totalMap,?_,?_⟩
      · simp only [list',list,List.append_assoc]
      · rw [List.take_succ,readTail,Option.toList_some]
        exact expansion.snoc extra all i
      · rw [Endpoint.indexAt_trans g g',tick,tick']
      · intro a ha
        have takeLen : (tail.take j).length = j := by simp [List.length_take,Nat.min_eq_left (show j ≤ tail.length by omega)]
        have oldLen : V'.path.length = I'.path.length + steps.length := by
          simpa only [Endpoint.instructions,List.length_map,List.length_append] using congrArg List.length list
        have newLen : W'.path.length = I'.path.length + (steps ++ extra ++ [i]).length := by
          have eq := congrArg List.length list'
          simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] at eq ⊢
          omega
        by_cases small : a ≤ j
        · have atOld : I'.path.length + pos a ≤ V'.path.length := by
            have bound := expansion.bound (show a ≤ (tail.take j).length by omega)
            omega
          obtain ⟨s,hs,receipt,pulled⟩ := stages a small
          have unchanged : W'.atStep (I'.path.length+pos' a) = V'.atStep (I'.path.length+pos a) := by
            simp only [pos',takeLen,if_pos small]
            exact g'.atStep_le atOld
          rw [unchanged]
          exact ⟨s,hs,receipt,pulled⟩
        · obtain rfl : a=j+1 := by omega
          have here : W'.atStep (I'.path.length+pos' (j+1)) = W' := by
            simp only [pos',takeLen,if_neg (by omega : ¬ j+1 ≤ j),← newLen,W'.atStep_length]
          rw [here]
          refine ⟨t ∘ v ∘ u,ht.comp (hv.comp hu),sel',?_⟩
          exact ⟨reindex Q (v ∘ u) (hv.comp hu),congrArg (· ∘ (v ∘ u)) pointQ⟩
  obtain ⟨E',g,v,steps,pos,hv,sel,list,expansion,maps,tick,stages⟩ := run tail.length le_rfl
  have eq : old tail.length = E := by change E.atStep (I.path.length+tail.length)=E; rw [← length,E.atStep_length]
  refine ⟨E',g,v,steps,pos,hv,?_,list,?_,?_,tick,stages⟩
  · have final {U : Endpoint source} (eq : U=E) (hU : U.Earlier E)
        (receipt : U.ComparedFieldsAt E' (U.inputAt E hU ∘ E.anchors.point ∘ (t ∘ v)) (U.indexAt E hU ∘ (t ∘ v))) :
        E.ComparedFieldsAt E' (E.anchors.point ∘ (t ∘ v)) (t ∘ v) := by
      subst U
      rwa [Endpoint.inputAt_refl,Endpoint.indexAt_refl,Function.id_comp,Function.id_comp] at receipt
    exact final eq (after tail.length) sel
  · rwa [List.take_length] at expansion
  · have final {U : Endpoint source} (eq : U=E) (hU : I.Earlier U) (map : InputMapsAlong hU g) : InputMapsAlong h g := by
      subst U
      exact map
    exact final eq (prior tail.length le_rfl) maps

#print axioms Earlier.replay_compared_marked

end Hilbert16.CleanRoom.Endpoint
