import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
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
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.SelectedHistoryIdentity
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistorySuffix
import Hilbert16.CleanRoom.Transport
/-! # Replaying selections and cuts on a selected copy at its own clock

A selection and a product cut are reproduced on a selected copy of their
chart without a further selection: the copy selects its anchors by the
identity and cuts the same rooms. A suffix of selections and cuts is therefore
replayed on a selected copy at the same selected clock, with the same total
input map and the identity index.
Source: `05-elimination.tex:233–262,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Endpoint

/-- Replay one actual instruction on a selected copy at its own selected
clock, with the identity index. -/
def SelectedStepId (U V : Endpoint source) (i : Instruction) : Prop :=
  ∀ (h : U.Earlier V) (t : ℕ → ℕ), StrictMono t → ∀ U' : Endpoint source,
    SelectedFields U U' (U.indexAt V h ∘ t) →
    ∃ (V' : Endpoint source) (g : U'.Earlier V'),
      SelectedFields V V' t ∧ V'.instructions = U'.instructions ++ [i] ∧
      HEq (U'.inputAt V' g) (U.inputAt V h) ∧ U'.indexAt V' g = id

end Endpoint

namespace StageHistory

variable {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}

set_option backward.isDefEq.respectTransparency false in
/-- A selection is replayed on a selected copy by the identity selection. -/
theorem selected_subsequence_id (H : StageHistory source Y B) (s : ℕ → ℕ) (hs : StrictMono s) :
    Endpoint.SelectedStepId H.endpoint (H.subsequence s hs).endpoint .select := by
  intro h t ht U' replay
  obtain ⟨B',H',rfl,free,points,clock⟩ := replay
  let E := H.subsequence s hs
  let E' := H'.subsequence id strictMono_id
  let g := H'.subsequence_earlier id strictMono_id
  have atIdx := H.subsequence_indexAt s hs h
  have gIdx := H'.subsequence_indexAt id strictMono_id g
  refine ⟨E'.endpoint,g,?_,H'.subsequence_instructions id strictMono_id,?_,gIdx⟩
  · apply selectedFields E E' rfl free t
    · change B'.point = B.point ∘ (s ∘ t)
      change B'.point = B.point ∘ (H.endpoint.indexAt E.endpoint h ∘ t) at points
      rwa [atIdx] at points
    · exact Endpoint.selected_step_clock h g t id clock gIdx
  · rw [H'.subsequence_inputAt id strictMono_id g,H.subsequence_inputAt s hs h]

set_option backward.isDefEq.respectTransparency false in
/-- A cut is replayed on a selected copy by the same cut. -/
theorem selected_narrow_id (H : StageHistory source Y B) (U : Set (Space N)) (W : Set (Space K))
    (cut : Stage.cuttable Y U W) (inside : ∀ a, B.point a ∈ productSet U W) :
    Endpoint.SelectedStepId H.endpoint (H.narrow U W cut inside).endpoint (.narrow U W) := by
  intro h t ht U' replay
  obtain ⟨B',H',rfl,free,points,clock⟩ := replay
  let E := H.narrow U W cut inside
  have maps := (Endpoint.at_last_step (D := H.endpoint) (E := E.endpoint) (i := .narrow U W)
    (f := id) (s := id) rfl).choose_spec
  have pEq : B'.point = B.point ∘ t := by
    change B'.point = B.point ∘ (H.endpoint.indexAt E.endpoint h ∘ t) at points
    rwa [maps.2] at points
  have inside' (a : ℕ) : B'.point a ∈ productSet U W := by rw [pEq]; exact inside (t a)
  let E' := H'.narrow U W cut inside'
  let g := H'.narrow_earlier U W cut inside'
  have maps' := (Endpoint.at_last_step (D := H'.endpoint) (E := E'.endpoint) (i := .narrow U W)
    (f := id) (s := id) rfl).choose_spec
  refine ⟨E'.endpoint,g,?_,H'.narrow_instructions U W cut inside',?_,maps'.2⟩
  · apply selectedFields E E' rfl free t
    · exact pEq
    · exact Endpoint.selected_step_clock h g t id clock maps'.2
  · rw [maps'.1,maps.1]

end StageHistory

namespace Endpoint

variable {I I' E : Endpoint source}

/-- Every actual selection and cut is reproducible on a selected copy at its
own selected clock. -/
theorem each_selected_step_front (E : Endpoint source) :
    E.EachStep (fun U V i => i.Front → SelectedStepId U V i) := by
  rcases E with ⟨Tag,M,K,N,d,G,c,Y,B,⟨free,H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f adm ok pos can ih =>
    exact ih.append (.absorb f) id (fun a => a + (Stage.store_tail Y B f ok r can).choose) rfl
      (fun _ front => front.elim)
  | move H M ok points ih =>
    exact ih.append M.instruction (M.input _) id rfl (fun _ front => by cases M <;> exact front.elim)
  | @implicit _ _ _ _ b u Y B H idx r reg ok s hs along ih =>
    exact ih.append (.solve b u idx) ((Stage.solveWithRaws Y B idx r reg).get ok).input s rfl
      (fun _ front => front.elim)
  | adjust H offset small fixed ok ih =>
    exact ih.append .adjust id id rfl (fun _ front => front.elim)
  | narrow H U W cut inside ih =>
    exact ih.append (.narrow U W) id id rfl
      (fun _ _ => (StageHistory.mk free H).selected_narrow_id U W cut inside)
  | subsequence H s hs ih =>
    exact ih.append .select id s rfl (fun _ _ => (StageHistory.mk free H).selected_subsequence_id s hs)

private theorem heq_comp' {α β γ α' β' γ' : Type} {f : β → γ} {f' : β' → γ'}
    {g : α → β} {g' : α' → β'} (ha : α=α') (hb : β=β') (hc : γ=γ')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ∘ g) (f' ∘ g') := by
  subst α'; subst β'; subst γ'
  rw [eq_of_heq hf,eq_of_heq hg]

private theorem heq_id' {α β : Type} (eq : α=β) : HEq (@id α) (@id β) := by subst β; rfl

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A suffix of selections and cuts is replayed on a selected copy at the same
selected clock, with the same total input map and the identity index. -/
theorem Earlier.replay_front (h : I.Earlier E) (front : ∀ i ∈ E.instructions.drop I.path.length, i.Front)
    (t : ℕ → ℕ) (ht : StrictMono t) (start : I.SelectedFields I' (I.indexAt E h ∘ t)) :
    ∃ (E' : Endpoint source) (g : I'.Earlier E'), E.SelectedFields E' t ∧
      E'.instructions = I'.instructions ++ E.instructions.drop I.path.length ∧
      HEq (I'.inputAt E' g) (I.inputAt E h) ∧ I'.indexAt E' g = id := by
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
      ∃ (V' : Endpoint source) (g : I'.Earlier V'),
        (old j).SelectedFields V' ((old j).indexAt E (after j) ∘ t) ∧
        V'.instructions = I'.instructions ++ tail.take j ∧
        HEq (I'.inputAt V' g) (I.inputAt (old j) (prior j hj)) ∧ I'.indexAt V' g = id := by
    induction j with
    | zero =>
      have eq : old 0 = I := by change E.atStep I.path.length = I; exact h.atStep_length
      have baseSel {U : Endpoint source} (eq : U=I) (hU : U.Earlier E) :
          U.SelectedFields I' (U.indexAt E hU ∘ t) := by
        subst U
        exact start
      have selected := baseSel eq (after 0)
      refine ⟨I',Or.inl rfl,selected,by simp,?_,I'.indexAt_refl _⟩
      rw [Endpoint.inputAt_refl]
      have oldMap {U : Endpoint source} (eq : U=I) (hU : I.Earlier U) :
          HEq (I.inputAt U hU) (@id (Space (I.n+I.k))) := by
        subst U
        rw [Endpoint.inputAt_refl]
      exact (heq_id' start.space_eq.symm).trans (oldMap eq (prior 0 hj)).symm
    | succ j ih =>
      have hj' : j < tail.length := by omega
      let i := tail[j]
      have readTail : tail[j]? = some i := List.getElem?_eq_getElem hj'
      have read : E.instructions[I.path.length+j]? = some i := by
        simpa only [tail,List.getElem?_drop,Nat.add_comm] using readTail
      have step : (old j).Earlier (old (j+1)) := Endpoint.EachStep.earlier E _ _ read
      have replay := E.each_selected_step_front _ _ read (front i (List.getElem_mem hj'))
      obtain ⟨V',g,sel,list,maps,tick⟩ := ih (by omega)
      have rel : (old j).SelectedFields V' ((old j).indexAt (old (j+1)) step ∘
          ((old (j+1)).indexAt E (after (j+1)) ∘ t)) := by
        have eq : (old j).indexAt E (after j) = (old j).indexAt (old (j+1)) step ∘
            (old (j+1)).indexAt E (after (j+1)) := Endpoint.indexAt_trans step (after (j+1))
        rw [eq] at sel
        exact sel
      obtain ⟨W',g',sel',list',maps',tick'⟩ := replay step _
        ((Endpoint.indexAt_strictMono (after (j+1))).comp ht) V' rel
      let g'' := g.trans g'
      have totalMap : HEq (I'.inputAt W' g'') (I.inputAt (old (j+1)) (prior (j+1) hj)) := by
        rw [Endpoint.inputAt_trans g g',show I.inputAt (old (j+1)) (prior (j+1) hj) =
          I.inputAt (old j) (prior j (by omega)) ∘ (old j).inputAt (old (j+1)) step from
          Endpoint.inputAt_trans (prior j (by omega)) step]
        exact heq_comp' sel'.space_eq.symm sel.space_eq.symm start.space_eq.symm maps maps'
      refine ⟨W',g'',sel',?_,totalMap,?_⟩
      · rw [list',list,List.take_succ,readTail,Option.toList_some,List.append_assoc]
      · rw [Endpoint.indexAt_trans g g',tick,tick']
        rfl
  obtain ⟨E',g,sel,list,maps,tick⟩ := run tail.length le_rfl
  have eq : old tail.length = E := by
    change E.atStep (I.path.length+tail.length) = E
    rw [← length]
    exact E.atStep_length
  refine ⟨E',g,?_,?_,?_,tick⟩
  · have finalSel {U : Endpoint source} (eq : U=E) (hU : U.Earlier E)
        (receipt : U.SelectedFields E' (U.indexAt E hU ∘ t)) : E.SelectedFields E' t := by
      subst U
      rwa [Endpoint.indexAt_refl,Function.id_comp] at receipt
    exact finalSel eq (after tail.length) sel
  · rwa [List.take_length] at list
  · have finalMap {U : Endpoint source} (eq : U=E) (hU : I.Earlier U)
        (read : HEq (I'.inputAt E' g) (I.inputAt U hU)) : HEq (I'.inputAt E' g) (I.inputAt E h) := by
      subst U
      exact read
    exact finalMap eq (prior tail.length le_rfl) maps

#print axioms StageHistory.selected_subsequence_id
#print axioms StageHistory.selected_narrow_id
#print axioms each_selected_step_front
#print axioms Earlier.replay_front

end Endpoint

end Hilbert16.CleanRoom
