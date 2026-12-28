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
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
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
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedHistoryIdentity
import Hilbert16.CleanRoom.Tools.CompletedHistoryMove
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedHistorySolve
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Transport
/-! # Exact replay of the finite suffix at its completed references -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- Every actual chronological instruction is reproducible on a
selected copy of its literal field list. -/
theorem each_completed_step (calculus : Packages.FormulaPacketClosure source) (E : Endpoint source) : E.EachStep CompletedStep := by
  rcases E with ⟨Tag,M,K,N,d,G,c,Y,B,⟨free,H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f adm ok pos can ih =>
    exact ih.append (.absorb f) id (fun a => a + (Stage.store_tail Y B f ok r can).choose) rfl
      (fun _ => (StageHistory.mk free H).completed_store calculus f adm ok pos can)
  | move H M ok points ih =>
    exact ih.append M.instruction (M.input _) id rfl (fun _ => (StageHistory.mk free H).completed_move M ok points)
  | @implicit _ _ _ _ b u Y B H idx r reg ok s hs along ih =>
    exact ih.append (.solve b u idx) ((Stage.solveWithRaws Y B idx r reg).get ok).input s rfl
      (fun _ => (StageHistory.mk free H).completed_implicit idx reg ok s hs along)
  | adjust H offset small fixed ok ih =>
    exact ih.append .adjust id id rfl (fun _ => (StageHistory.mk free H).completed_adjust offset small fixed ok)
  | narrow H U W cut inside ih =>
    exact ih.append (.narrow U W) id id rfl (fun _ => (StageHistory.mk free H).completed_narrow U W cut inside)
  | subsequence H s hs ih =>
    exact ih.append .select id s rfl (fun _ => (StageHistory.mk free H).completed_subsequence s hs)

variable {I I' E U V : Endpoint source}

private theorem heq_comp {α β γ α' β' γ' : Type} {f : β → γ} {f' : β' → γ'}
    {g : α → β} {g' : α' → β'} (ha : α=α') (hb : β=β') (hc : γ=γ')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ∘ g) (f' ∘ g') := by
  subst α'; subst β'; subst γ'
  rw [eq_of_heq hf,eq_of_heq hg]

private theorem heq_id {α β : Type} (eq : α=β) : HEq (@id α) (@id β) := by subst β; rfl

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replay the actual suffix on an admitted regime of its output fields.
The pullback regimes determine the points at every stage, preserving
the exact instruction list and the maps of its completed changes.
Source: `05-elimination.tex:636–659,870–877,943–949`. -/
theorem Earlier.replay_completed_on_regime_with_maps (h : I.Earlier E) (calculus : Packages.FormulaPacketClosure source)
    (B : PacketRegimeWitness E.field.core) (reference t : ℕ → ℕ) (ht : StrictMono t)
    (regimes : ∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
      ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ B.point ∘ t))
    (start : I.FieldsAt I' (I.inputAt E h ∘ B.point ∘ t) (I.indexAt E h ∘ reference ∘ t)) :
    ∃ (E' : Endpoint source) (g : I'.Earlier E') (v : ℕ → ℕ), StrictMono v ∧
      E.FieldsAt E' (B.point ∘ (t ∘ v)) (reference ∘ (t ∘ v)) ∧
      E'.instructions = I'.instructions ++ E.instructions.drop I.path.length ∧
      HEq (I'.inputAt E' g) (I.inputAt E h) ∧ I'.indexAt E' g = v ∧
      ∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (I.path.length+j)).FieldsAt (E'.atStep (I'.path.length+j))
          ((E.atStep (I.path.length+j)).inputAt E (E.atStep_earlier _) ∘ B.point ∘ s)
          ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) ∘ reference ∘ s) ∧
          ∃ (old : I.Earlier (E.atStep (I.path.length+j))) (new : I'.Earlier (E'.atStep (I'.path.length+j))),
            HEq (I'.inputAt _ new) (I.inputAt _ old) := by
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
        (old j).FieldsAt V' ((old j).inputAt E (after j) ∘ B.point ∘ (t ∘ v))
          ((old j).indexAt E (after j) ∘ reference ∘ (t ∘ v)) ∧
        V'.instructions = I'.instructions ++ tail.take j ∧
        HEq (I'.inputAt V' g) (I.inputAt (old j) (prior j hj)) ∧ I'.indexAt V' g = v ∧
        ∀ a ≤ j, ∃ s : ℕ → ℕ, StrictMono s ∧ (old a).FieldsAt (V'.atStep (I'.path.length+a))
           ((old a).inputAt E (after a) ∘ B.point ∘ s) ((old a).indexAt E (after a) ∘ reference ∘ s) ∧
          ∃ (p : I.Earlier (old a)) (q : I'.Earlier (V'.atStep (I'.path.length+a))),
            HEq (I'.inputAt _ q) (I.inputAt _ p) := by
    induction j with
    | zero =>
      have eq : old 0 = I := by change E.atStep I.path.length = I; exact h.atStep_length
      have baseSel {U : Endpoint source} (eq : U=I) (hU : U.Earlier E) :
          U.FieldsAt I' (U.inputAt E hU ∘ B.point ∘ (t ∘ id)) (U.indexAt E hU ∘ reference ∘ (t ∘ id)) := by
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
      refine ⟨I',g,id,strictMono_id,selected,by simp,maps₀,I'.indexAt_refl _,?_⟩
      intro a ha
      obtain rfl : a=0 := by omega
      change ∃ s, StrictMono s ∧ (old 0).FieldsAt (I'.atStep I'.path.length)
        ((old 0).inputAt E (after 0) ∘ B.point ∘ s) ((old 0).indexAt E (after 0) ∘ reference ∘ s) ∧
        ∃ (p : I.Earlier (old 0)) (q : I'.Earlier (I'.atStep I'.path.length)), HEq (I'.inputAt _ q) (I.inputAt _ p)
      rw [I'.atStep_length]
      exact ⟨t ∘ id,ht.comp strictMono_id,selected,prior 0 hj,g,maps₀⟩
    | succ j ih =>
      have hj' : j < tail.length := by omega
      let i := tail[j]
      have readTail : tail[j]? = some i := List.getElem?_eq_getElem hj'
      have read : E.instructions[I.path.length+j]? = some i := by
        simpa only [tail,List.getElem?_drop,Nat.add_comm] using readTail
      have step : (old j).Earlier (old (j+1)) := Endpoint.EachStep.earlier E _ _ read
      have replay := E.each_completed_step calculus _ _ read
      obtain ⟨V',g,v,hv,sel,list,maps,tick,stages⟩ := ih (by omega)
      obtain ⟨Q,pointQ⟩ := regimes (I.path.length+j+1) (by omega)
      let W := reindex Q v hv
      have pointW : W.point = (old (j+1)).inputAt E (after (j+1)) ∘ B.point ∘ (t ∘ v) :=
        congrArg (· ∘ v) pointQ
      have rel : (old j).FieldsAt V' ((old j).inputAt (old (j+1)) step ∘ W.point)
          ((old j).indexAt (old (j+1)) step ∘ ((old (j+1)).indexAt E (after (j+1)) ∘ reference ∘ (t ∘ v))) := by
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
      refine ⟨W',g'',v ∘ u,hv.comp hu,sel',?_,totalMap,?_,?_⟩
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
  obtain ⟨E',g,v,hv,sel,list,maps,tick,stages⟩ := run tail.length le_rfl
  have eq : old tail.length = E := by change E.atStep (I.path.length+tail.length) = E; rw [← length,E.atStep_length]
  refine ⟨E',g,v,hv,?_,?_,?_,tick,stages⟩
  · have finalSel {U : Endpoint source} (eq : U=E) (hU : U.Earlier E)
        (receipt : U.FieldsAt E' (U.inputAt E hU ∘ B.point ∘ (t ∘ v)) (U.indexAt E hU ∘ reference ∘ (t ∘ v))) : E.FieldsAt E' (B.point ∘ (t ∘ v)) (reference ∘ (t ∘ v)) := by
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

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The active suffix can be replayed with each stage anchored at the
actual pullback of a selected completed point. The same fields,
instructions and input maps are used, including the zero corrections
at the already completed references. -/
theorem Earlier.replay_completed_with_maps (h : I.Earlier E) (calculus : Packages.FormulaPacketClosure source)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (regimes : ∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
      ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ t))
    (start : I.FieldsAt I' (I.inputAt E h ∘ E.anchors.point ∘ t) (I.indexAt E h ∘ t)) :
    ∃ (E' : Endpoint source) (g : I'.Earlier E') (v : ℕ → ℕ), StrictMono v ∧
      E.SelectedFields E' (t ∘ v) ∧
      E'.instructions = I'.instructions ++ E.instructions.drop I.path.length ∧
      HEq (I'.inputAt E' g) (I.inputAt E h) ∧ I'.indexAt E' g = v ∧
      ∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (I.path.length+j)).FieldsAt (E'.atStep (I'.path.length+j))
          ((E.atStep (I.path.length+j)).inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s)
          ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) ∘ s) ∧
          ∃ (old : I.Earlier (E.atStep (I.path.length+j))) (new : I'.Earlier (E'.atStep (I'.path.length+j))),
            HEq (I'.inputAt _ new) (I.inputAt _ old) := by
  exact h.replay_completed_on_regime_with_maps calculus E.anchors id t ht regimes start

/-- The selected stage-field receipts also give the earlier version
without the individual prefix maps. -/
theorem Earlier.replay_completed (h : I.Earlier E) (calculus : Packages.FormulaPacketClosure source)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (regimes : ∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
      ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ t))
    (start : I.FieldsAt I' (I.inputAt E h ∘ E.anchors.point ∘ t) (I.indexAt E h ∘ t)) :
    ∃ (E' : Endpoint source) (g : I'.Earlier E') (v : ℕ → ℕ), StrictMono v ∧
      E.SelectedFields E' (t ∘ v) ∧
      E'.instructions = I'.instructions ++ E.instructions.drop I.path.length ∧
      HEq (I'.inputAt E' g) (I.inputAt E h) ∧ I'.indexAt E' g = v ∧
      ∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (I.path.length+j)).FieldsAt (E'.atStep (I'.path.length+j))
          ((E.atStep (I.path.length+j)).inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s)
          ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) ∘ s) := by
  obtain ⟨E',g,v,hv,sel,list,maps,tick,stages⟩ := h.replay_completed_with_maps calculus t ht regimes start
  refine ⟨E',g,v,hv,sel,list,maps,tick,fun j hj => ?_⟩
  obtain ⟨s,hs,receipt,_⟩ := stages j hj
  exact ⟨s,hs,receipt⟩

#print axioms each_completed_step
#print axioms Earlier.replay_completed_on_regime_with_maps
#print axioms Earlier.replay_completed_with_maps
#print axioms Earlier.replay_completed

end Hilbert16.CleanRoom.Endpoint
