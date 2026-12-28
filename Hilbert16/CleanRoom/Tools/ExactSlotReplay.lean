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
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedHistorySuffix
import Hilbert16.CleanRoom.Tools.SlotExactCopy
/-! # Exact copies after a correction slot

Replaying a suffix at the pullbacks of one regime keeps, at every stage,
the map to the end as well as the map from the start. Each replayed step
sends the next anchor to the reading of the previous one, so every stage
of the copy is anchored at the readings of its own final anchors through
its own maps. With the correction slot this holds after the slot for a copy
of every endpoint.
Source: `05-elimination.tex:138–155,334–378,387–400,636–659,870–877`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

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

private theorem heq_inputAt_refl {U V : Endpoint source} (eq : U = V) (hU : U.Earlier V) :
    HEq (U.inputAt V hU) (@id (Space (V.n + V.k))) := by
  subst eq
  rw [Endpoint.inputAt_refl]

private theorem heq_inputAt_both {U V U' V' : Endpoint source} (e : U = V) (e' : U' = V')
    (hU : U.Earlier V) (hU' : U'.Earlier V') (sp : Space (V.n + V.k) = Space (V'.n + V'.k)) :
    HEq (U.inputAt V hU) (U'.inputAt V' hU') :=
  (heq_inputAt_refl e hU).trans ((heq_id sp).trans (heq_inputAt_refl e' hU').symm)

private theorem heq_to_end {U X Z : Endpoint source} (eq : X = Z) {τ : Type} {f : τ}
    (p : U.Earlier X) (h : HEq f (U.inputAt X p)) : ∃ p' : U.Earlier Z, HEq f (U.inputAt Z p') := by
  subst eq
  exact ⟨p, h⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replay the actual suffix on an admitted regime of its output fields,
recording at every stage the map to the end as well as the map from the
start. -/
theorem Earlier.replay_completed_on_regime_exact (h : I.Earlier E) (calculus : Packages.FormulaPacketClosure source)
    (B : PacketRegimeWitness E.field.core) (reference t : ℕ → ℕ) (ht : StrictMono t)
    (regimes : ∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
      ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ B.point ∘ t))
    (start : I.FieldsAt I' (I.inputAt E h ∘ B.point ∘ t) (I.indexAt E h ∘ reference ∘ t)) :
    ∃ (E' : Endpoint source) (g : I'.Earlier E') (v : ℕ → ℕ), StrictMono v ∧
      E.FieldsAt E' (B.point ∘ (t ∘ v)) (reference ∘ (t ∘ v)) ∧
      E'.instructions = I'.instructions ++ E.instructions.drop I.path.length ∧
      HEq (I'.inputAt E' g) (I.inputAt E h) ∧ I'.indexAt E' g = v ∧
      (∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (I.path.length+j)).FieldsAt (E'.atStep (I'.path.length+j))
          ((E.atStep (I.path.length+j)).inputAt E (E.atStep_earlier _) ∘ B.point ∘ s)
          ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) ∘ reference ∘ s) ∧
          ∃ (old : I.Earlier (E.atStep (I.path.length+j))) (new : I'.Earlier (E'.atStep (I'.path.length+j))),
            HEq (I'.inputAt _ new) (I.inputAt _ old)) ∧
      ∀ j ≤ (E.instructions.drop I.path.length).length,
        ∃ (old : (E.atStep (I.path.length+j)).Earlier E) (new : (E'.atStep (I'.path.length+j)).Earlier E'),
          HEq ((E'.atStep (I'.path.length+j)).inputAt E' new) ((E.atStep (I.path.length+j)).inputAt E old) := by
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
        (∀ a ≤ j, ∃ s : ℕ → ℕ, StrictMono s ∧ (old a).FieldsAt (V'.atStep (I'.path.length+a))
           ((old a).inputAt E (after a) ∘ B.point ∘ s) ((old a).indexAt E (after a) ∘ reference ∘ s) ∧
          ∃ (p : I.Earlier (old a)) (q : I'.Earlier (V'.atStep (I'.path.length+a))),
            HEq (I'.inputAt _ q) (I.inputAt _ p)) ∧
        ∀ a ≤ j, ∃ (p : (old a).Earlier (old j)) (q : (V'.atStep (I'.path.length+a)).Earlier V'),
          HEq ((V'.atStep (I'.path.length+a)).inputAt V' q) ((old a).inputAt (old j) p) := by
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
      refine ⟨I',g,id,strictMono_id,selected,by simp,maps₀,I'.indexAt_refl _,?_,?_⟩
      swap
      · intro a ha
        obtain rfl : a=0 := by omega
        have sp : Space (I'.n+I'.k) = Space ((old 0).n+(old 0).k) := by
          rw [eq]
          exact start.space_eq.symm
        exact ⟨Or.inl rfl, I'.atStep_earlier _, heq_inputAt_both I'.atStep_length rfl _ _ sp⟩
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
      obtain ⟨V',g,v,hv,sel,list,maps,tick,stages,exactIH⟩ := ih (by omega)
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
      · intro a ha
        have len : V'.path.length = I'.path.length+j := by
          have eq := congrArg List.length list
          simpa [Endpoint.instructions,List.length_take, min_eq_left (show j ≤ tail.length by omega)] using eq
        by_cases le : a ≤ j
        · obtain ⟨p,q,hpq⟩ := exactIH a le
          obtain ⟨s,hs,receipt,_⟩ := stages a le
          rw [g'.atStep_le (by rw [len]; omega)]
          refine ⟨p.trans step,q.trans g',?_⟩
          rw [Endpoint.inputAt_trans q g',Endpoint.inputAt_trans p step]
          exact heq_comp sel'.space_eq.symm sel.space_eq.symm receipt.space_eq.symm hpq maps'
        · obtain rfl : a=j+1 := by omega
          have len' : W'.path.length = I'.path.length+(j+1) := by
            have eq := congrArg List.length list'
            simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] at eq
            omega
          refine ⟨Or.inl rfl,W'.atStep_earlier _,?_⟩
          exact heq_inputAt_both (by rw [← len',W'.atStep_length]) rfl _ _ sel'.space_eq.symm
  obtain ⟨E',g,v,hv,sel,list,maps,tick,stages,exactR⟩ := run tail.length le_rfl
  have eq : old tail.length = E := by change E.atStep (I.path.length+tail.length) = E; rw [← length,E.atStep_length]
  refine ⟨E',g,v,hv,?_,?_,?_,tick,stages,?_⟩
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
  · intro j hj
    obtain ⟨p,q,hpq⟩ := exactR j hj
    obtain ⟨p',h'⟩ := heq_to_end eq p hpq
    exact ⟨p',q,h'⟩

/-- A stage anchored at the readings of the final anchors along a selection,
with the map to the end of the original, is anchored at the readings of its
own final anchors through its own map: the clocks match the selections, and
the clock of the original end is injective. -/
theorem reading_of_fields {U V U' V' : Endpoint source} (hUV : U.Earlier V) (hUV' : U'.Earlier V')
    {s τ : ℕ → ℕ}
    (stage : U.FieldsAt U' (U.inputAt V hUV ∘ V.anchors.point ∘ s) (U.indexAt V hUV ∘ s))
    (final : V.FieldsAt V' (V.anchors.point ∘ τ) τ)
    (maps : HEq (U'.inputAt V' hUV') (U.inputAt V hUV)) (a : ℕ) :
    U'.anchors.point (U'.indexAt V' hUV' a) = U'.inputAt V' hUV' (V'.anchors.point a) := by
  have clock : τ a = s (U'.indexAt V' hUV' a) := by
    obtain ⟨_, _, _, _, _, c₁⟩ := stage
    obtain ⟨_, _, _, _, _, c₂⟩ := final
    have h1 := congrFun c₂ a
    have h2 := congrFun hUV'.index_eq a
    have h3 := congrFun c₁ (U'.indexAt V' hUV' a)
    have h4 := congrFun hUV.index_eq (s (U'.indexAt V' hUV' a))
    simp only [Function.comp_apply] at h1 h2 h3 h4
    have e : V.index (τ a) = V.index (s (U'.indexAt V' hUV' a)) := by
      rw [← h1, h2, h3, ← h4]
    exact V.history.strict.injective e
  obtain ⟨B₁, H₁, e₁, _, p₁, _⟩ := stage
  obtain ⟨B₂, H₂, e₂, _, p₂, _⟩ := final
  subst e₁ e₂
  have mapEq : H₁.endpoint.inputAt H₂.endpoint hUV' = U.inputAt V hUV := eq_of_heq maps
  change B₁.point (H₁.endpoint.indexAt H₂.endpoint hUV' a) =
    H₁.endpoint.inputAt H₂.endpoint hUV' (B₂.point a)
  rw [p₁, p₂, mapEq]
  simp only [Function.comp_apply]
  rw [clock]

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every endpoint after a correction slot has an exact copy: the same fields
and instructions, final anchors on a selection of the original ones, and
every stage from the slot on anchored at the readings of its own final
anchors through its own maps. -/
theorem _root_.Hilbert16.CleanRoom.StageHistory.slot_exact
    {Tag : Type} {m' k' n' d : ℕ} {F' : FlagSignature m' k'} {b' : Space n'}
    {Y : Fin (d + 1) → RealPacketField Tag F' n' b'} {B : PacketRegimeWitness (Y 0).core}
    (calculus : Packages.FormulaPacketClosure source) (H : StageHistory source Y B)
    {s₁ : ℕ → ℕ} {h₁ : StrictMono s₁} {s₂ : ℕ → ℕ} {h₂ : StrictMono s₂}
    {offset : ℕ → Space (n' + k')} {small : Tendsto offset atTop (𝓝 0)}
    {fixed : ∀ a i, offset a (Fin.natAdd n' (H.oldFree i)) = 0}
    {ok : RegimeAt (Y 0).core (fun a => B.point (s₁ (s₂ a)) + offset a)}
    {I E : Endpoint source} (hI : (H.slot s₁ h₁ s₂ h₂ offset small fixed ok).endpoint = I)
    (h : I.Earlier E) :
    ∃ (I' E' : Endpoint source) (_ : I'.Earlier E') (τ : ℕ → ℕ), StrictMono τ ∧
      (∃ (s₂' : ℕ → ℕ) (h₂' : StrictMono s₂') (offset' : ℕ → Space (n' + k'))
        (small' : Tendsto offset' atTop (𝓝 0))
        (fixed' : ∀ a i, offset' a (Fin.natAdd n' (H.oldFree i)) = 0)
        (ok' : RegimeAt (Y 0).core (fun a => B.point (s₁ (s₂' a)) + offset' a)),
        (H.slot s₁ h₁ s₂' h₂' offset' small' fixed' ok').endpoint = I') ∧
      E.FieldsAt E' (E.anchors.point ∘ τ) τ ∧ E'.instructions = E.instructions ∧
      ∀ j ≤ (E.instructions.drop I.path.length).length,
        ∃ new : (E'.atStep (I'.path.length + j)).Earlier E', ∀ a,
          (E'.atStep (I'.path.length + j)).anchors.point
              ((E'.atStep (I'.path.length + j)).indexAt E' new a) =
            (E'.atStep (I'.path.length + j)).inputAt E' new (E'.anchors.point a) := by
  obtain ⟨t, ht, regimes, I', slotI', instr, start⟩ := H.slot_start hI h
  obtain ⟨E', g, v, hv, sel, list, _, _, stages, ends⟩ :=
    h.replay_completed_on_regime_exact calculus E.anchors id t ht regimes start
  have same : E'.instructions = E.instructions := by
    rw [list, instr, ← h.instructions_eq, List.take_append_drop]
  refine ⟨I', E', g, t ∘ v, ht.comp hv, slotI', sel, same, fun j hj => ?_⟩
  obtain ⟨s, _, receipt, _⟩ := stages j hj
  obtain ⟨old, new, hmap⟩ := ends j hj
  exact ⟨new, Endpoint.reading_of_fields old new receipt sel hmap⟩

#print axioms Earlier.replay_completed_on_regime_exact
#print axioms reading_of_fields
#print axioms StageHistory.slot_exact

end Hilbert16.CleanRoom.Endpoint
