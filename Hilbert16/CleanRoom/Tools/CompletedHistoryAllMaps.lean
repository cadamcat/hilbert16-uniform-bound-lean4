import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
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
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedHistorySuffix
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # All interval maps of the replay at completed references -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

variable {I I' E U V : Endpoint source}

private theorem heq_comp {α β γ α' β' γ' : Type} {f : β → γ} {f' : β' → γ'}
    {g : α → β} {g' : α' → β'} (ha : α=α') (hb : β=β') (hc : γ=γ')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ∘ g) (f' ∘ g') := by
  subst α'; subst β'; subst γ'
  rw [eq_of_heq hf,eq_of_heq hg]

private theorem heq_id {α β : Type} (eq : α=β) : HEq (@id α) (@id β) := by subst β; rfl

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The active suffix can be replayed with each stage anchored at the
actual pullback of a selected completed point. The same fields,
instructions and input maps are used, including the zero corrections
at the already completed references. -/
theorem Earlier.replay_completed_with_interval_maps (h : I.Earlier E) (calculus : Packages.FormulaPacketClosure source)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (regimes : ∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
      ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ t))
    (start : I.FieldsAt I' (I.inputAt E h ∘ E.anchors.point ∘ t) (I.indexAt E h ∘ t)) :
    ∃ (E' : Endpoint source) (g : I'.Earlier E') (v : ℕ → ℕ), StrictMono v ∧
      E.SelectedFields E' (t ∘ v) ∧
      E'.instructions = I'.instructions ++ E.instructions.drop I.path.length ∧
      HEq (I'.inputAt E' g) (I.inputAt E h) ∧ I'.indexAt E' g = v ∧
      (∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (I.path.length+j)).FieldsAt (E'.atStep (I'.path.length+j))
          ((E.atStep (I.path.length+j)).inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s)
          ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) ∘ s) ∧
          ∃ (old : I.Earlier (E.atStep (I.path.length+j))) (new : I'.Earlier (E'.atStep (I'.path.length+j))),
            HEq (I'.inputAt _ new) (I.inputAt _ old)) ∧
      ∀ a b, a ≤ b → b ≤ (E.instructions.drop I.path.length).length →
        ∃ (old : (E.atStep (I.path.length+a)).Earlier (E.atStep (I.path.length+b)))
          (new : (E'.atStep (I'.path.length+a)).Earlier (E'.atStep (I'.path.length+b))),
          HEq ((E'.atStep (I'.path.length+a)).inputAt _ new) ((E.atStep (I.path.length+a)).inputAt _ old) := by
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
        (old j).FieldsAt V' ((old j).inputAt E (after j) ∘ E.anchors.point ∘ (t ∘ v))
          ((old j).indexAt E (after j) ∘ (t ∘ v)) ∧
        V'.instructions = I'.instructions ++ tail.take j ∧
        HEq (I'.inputAt V' g) (I.inputAt (old j) (prior j hj)) ∧ I'.indexAt V' g = v ∧
        (∀ a ≤ j, ∃ s : ℕ → ℕ, StrictMono s ∧ (old a).FieldsAt (V'.atStep (I'.path.length+a))
           ((old a).inputAt E (after a) ∘ E.anchors.point ∘ s) ((old a).indexAt E (after a) ∘ s) ∧
          ∃ (p : I.Earlier (old a)) (q : I'.Earlier (V'.atStep (I'.path.length+a))),
            HEq (I'.inputAt _ q) (I.inputAt _ p)) ∧
        ∀ a b, a ≤ b → b ≤ j →
          ∃ (p : (old a).Earlier (old b)) (q : (V'.atStep (I'.path.length+a)).Earlier (V'.atStep (I'.path.length+b))),
          HEq ((V'.atStep (I'.path.length+a)).inputAt _ q) ((old a).inputAt _ p) := by
    induction j with
    | zero =>
      have eq : old 0 = I := by change E.atStep I.path.length = I; exact h.atStep_length
      have baseSel {U : Endpoint source} (eq : U=I) (hU : U.Earlier E) :
          U.FieldsAt I' (U.inputAt E hU ∘ E.anchors.point ∘ (t ∘ id)) (U.indexAt E hU ∘ (t ∘ id)) := by
        subst U
        simpa only [Function.comp_id] using start
      have selected := baseSel eq (after 0)
      let g : I'.Earlier I' := Or.inl rfl
      have maps₀ : HEq (I'.inputAt I' g) (I.inputAt (old 0) (prior 0 hj)) := by
        rw [Endpoint.inputAt_refl]
        have oldMap {U : Endpoint source} (eq : U=I) (hU : I.Earlier U) :
            HEq (I.inputAt U hU) (@id (Space (I.n+I.k))) := by
          subst U
          rw [Endpoint.inputAt_refl]
        exact (heq_id start.space_eq.symm).trans (oldMap eq (prior 0 hj)).symm
      refine ⟨I',g,id,strictMono_id,selected,by simp,maps₀,I'.indexAt_refl _,?_,?_⟩
      · intro a ha
        obtain rfl : a=0 := by omega
        change ∃ s, StrictMono s ∧ (old 0).FieldsAt (I'.atStep I'.path.length)
          ((old 0).inputAt E (after 0) ∘ E.anchors.point ∘ s) ((old 0).indexAt E (after 0) ∘ s) ∧
          ∃ (p : I.Earlier (old 0)) (q : I'.Earlier (I'.atStep I'.path.length)), HEq (I'.inputAt _ q) (I.inputAt _ p)
        rw [I'.atStep_length]
        exact ⟨t ∘ id,ht.comp strictMono_id,selected,prior 0 hj,g,maps₀⟩
      · intro a b hab hb
        obtain rfl : b=0 := by omega
        obtain rfl : a=0 := by omega
        change ∃ (p : (old 0).Earlier (old 0)) (q : (I'.atStep I'.path.length).Earlier (I'.atStep I'.path.length)),
          HEq ((I'.atStep I'.path.length).inputAt _ q) ((old 0).inputAt _ p)
        rw [I'.atStep_length]
        refine ⟨Or.inl rfl,Or.inl rfl,?_⟩
        rw [Endpoint.inputAt_refl,Endpoint.inputAt_refl]
        exact heq_id selected.space_eq.symm
    | succ j ih =>
      have hj' : j < tail.length := by omega
      let i := tail[j]
      have readTail : tail[j]? = some i := List.getElem?_eq_getElem hj'
      have read : E.instructions[I.path.length+j]? = some i := by
        simpa only [tail,List.getElem?_drop,Nat.add_comm] using readTail
      have step : (old j).Earlier (old (j+1)) := Endpoint.EachStep.earlier E _ _ read
      have replay := E.each_completed_step calculus _ _ read
      obtain ⟨V',g,v,hv,sel,list,maps,tick,stages,intervals⟩ := ih (by omega)
      obtain ⟨Q,pointQ⟩ := regimes (I.path.length+j+1) (by omega)
      let W := reindex Q v hv
      have pointW : W.point = (old (j+1)).inputAt E (after (j+1)) ∘ E.anchors.point ∘ (t ∘ v) :=
        congrArg (· ∘ v) pointQ
      have rel : (old j).FieldsAt V' ((old j).inputAt (old (j+1)) step ∘ W.point)
          ((old j).indexAt (old (j+1)) step ∘ ((old (j+1)).indexAt E (after (j+1)) ∘ (t ∘ v))) := by
        have eq : (old j).indexAt E (after j) = (old j).indexAt (old (j+1)) step ∘
            (old (j+1)).indexAt E (after (j+1)) := Endpoint.indexAt_trans step (after (j+1))
        have read : (old j).inputAt E (after j) = (old j).inputAt (old (j+1)) step ∘
            (old (j+1)).inputAt E (after (j+1)) := Endpoint.inputAt_trans step (after (j+1))
        rw [eq,read] at sel
        rw [pointW]
        exact sel
      obtain ⟨W',g',u,hu,sel',list',maps',tick'⟩ := replay step _ W V' rel
      rw [pointW] at sel'
      let g'' := g.trans g'
      have totalMap : HEq (I'.inputAt W' g'') (I.inputAt (old (j+1)) (prior (j+1) hj)) := by
        rw [Endpoint.inputAt_trans g g',show I.inputAt (old (j+1)) (prior (j+1) hj) =
          I.inputAt (old j) (prior j (by omega)) ∘ (old j).inputAt (old (j+1)) step from
          Endpoint.inputAt_trans (prior j (by omega)) step]
        exact heq_comp sel'.space_eq.symm sel.space_eq.symm start.space_eq.symm maps maps'
      refine ⟨W',g'',v ∘ u,hv.comp hu,sel',?_,totalMap,?_,?_,?_⟩
      · rw [list',list,List.take_succ,readTail,Option.toList_some,List.append_assoc]
      · rw [Endpoint.indexAt_trans g g',tick,tick']
      · intro a ha
        have len : V'.path.length = I'.path.length+j := by
          have eq := congrArg List.length list
          simpa [Endpoint.instructions,List.length_take, min_eq_left (show j ≤ tail.length by omega)] using eq
        by_cases le : a ≤ j
        · obtain ⟨s,hs,receipt⟩ := stages a le
          rw [g'.atStep_le (by rw [len]; omega)]
          exact ⟨s,hs,receipt⟩
        · obtain rfl : a=j+1 := by omega
          have len' : W'.path.length = I'.path.length+(j+1) := by
            have eq := congrArg List.length list'
            simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] at eq
            omega
          rw [← len',W'.atStep_length]
          exact ⟨t ∘ v ∘ u,ht.comp (hv.comp hu),sel',prior (j+1) hj,g'',totalMap⟩
      · intro a b hab hb
        have len : V'.path.length = I'.path.length+j := by
          have eq := congrArg List.length list
          simpa [Endpoint.instructions,List.length_take,min_eq_left (show j ≤ tail.length by omega)] using eq
        have len' : W'.path.length = I'.path.length+(j+1) := by
          have eq := congrArg List.length list'
          simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] at eq
          omega
        by_cases le : b ≤ j
        · rw [g'.atStep_le (show I'.path.length+a ≤ V'.path.length by rw [len]; omega),
            g'.atStep_le (show I'.path.length+b ≤ V'.path.length by rw [len]; omega)]
          exact intervals a b hab le
        · obtain rfl : b=j+1 := by omega
          rw [← len',W'.atStep_length]
          by_cases la : a ≤ j
          · have oldEnd : V'.atStep (I'.path.length+j) = V' := by rw [← len,V'.atStep_length]
            obtain ⟨p,q,m⟩ := intervals a j la le_rfl
            have transport {U : Endpoint source} (eq : U=V')
                (q : (V'.atStep (I'.path.length+a)).Earlier U)
                (m : HEq ((V'.atStep (I'.path.length+a)).inputAt U q) ((old a).inputAt (old j) p)) :
                ∃ q' : (V'.atStep (I'.path.length+a)).Earlier V',
                  HEq ((V'.atStep (I'.path.length+a)).inputAt V' q') ((old a).inputAt (old j) p) := by
              subst U
              exact ⟨q,m⟩
            obtain ⟨q,m⟩ := transport oldEnd q m
            obtain ⟨s,hs,receipt,_⟩ := stages a la
            rw [g'.atStep_le (by rw [len]; omega)]
            refine ⟨p.trans step,q.trans g',?_⟩
            rw [Endpoint.inputAt_trans p step,Endpoint.inputAt_trans q g']
            exact heq_comp sel'.space_eq.symm sel.space_eq.symm receipt.space_eq.symm m maps'
          · obtain rfl : a=j+1 := by omega
            rw [← len',W'.atStep_length]
            refine ⟨Or.inl rfl,Or.inl rfl,?_⟩
            rw [Endpoint.inputAt_refl,Endpoint.inputAt_refl]
            exact heq_id sel'.space_eq.symm
  obtain ⟨E',g,v,hv,sel,list,maps,tick,stages,intervals⟩ := run tail.length le_rfl
  have eq : old tail.length = E := by change E.atStep (I.path.length+tail.length) = E; rw [← length,E.atStep_length]
  refine ⟨E',g,v,hv,?_,?_,?_,tick,stages,intervals⟩
  · have finalSel {U : Endpoint source} (eq : U=E) (hU : U.Earlier E)
        (receipt : U.FieldsAt E' (U.inputAt E hU ∘ E.anchors.point ∘ (t ∘ v)) (U.indexAt E hU ∘ (t ∘ v))) : E.SelectedFields E' (t ∘ v) := by
      subst U
      simp only [Endpoint.inputAt_refl,Endpoint.indexAt_refl,Function.id_comp] at receipt
      exact receipt
    exact finalSel eq (after tail.length) sel
  · rwa [List.take_length] at list
  · have finalMap {U : Endpoint source} (eq : U=E) (hU : I.Earlier U)
        (read : HEq (I'.inputAt E' g) (I.inputAt U hU)) : HEq (I'.inputAt E' g) (I.inputAt E h) := by
      subst U
      exact read
    exact finalMap eq (prior tail.length le_rfl) maps

#print axioms Earlier.replay_completed_with_interval_maps

end Hilbert16.CleanRoom.Endpoint
