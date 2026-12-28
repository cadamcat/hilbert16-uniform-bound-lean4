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
import Hilbert16.CleanRoom.Tools.ComparedHistoryNoCuts
import Hilbert16.CleanRoom.Tools.ComparedHistorySolve
import Hilbert16.CleanRoom.Tools.ComparedHistorySteps
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.ComparedInputComposition
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.SelectedHistoryDrop
/-! # A finite corresponding history on its completed reference clock -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I I' E : Endpoint source}

/-- A list with the same literal instructions, possibly preceded by
additional selections needed to enter the freshly calculated rooms. -/
inductive SelectExpanded : List Instruction → List Instruction → Prop
  | nil : SelectExpanded [] []
  | snoc {old new : List Instruction} (h : SelectExpanded old new)
      (extra : List Instruction) (select : ∀ j ∈ extra, j = .select) (i : Instruction) :
      SelectExpanded (old ++ [i]) (new ++ extra ++ [i])

private theorem heq_id {α β : Type} (eq : α=β) : HEq (@id α) (@id β) := by subst β; rfl

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A fresh corresponding start at the actual completed pullback
admits the whole old instruction suffix, on its own tested fields.
The literal list is preserved up to additional selections, all
completed independent inputs are exact on the further clock, and
relative input maps compose along every common admitted new regime. -/
theorem Earlier.replay_compared_steps (h : I.Earlier E)
    (stepsReplay : ∀ j i, I.path.length ≤ j → E.instructions[j]? = some i →
      ComparedStepAlong (E.atStep j) (E.atStep (j+1)) i) (t : ℕ → ℕ) (ht : StrictMono t)
    (regimes : ∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
      ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ t))
    (start : I.ComparedFieldsAt I' (I.inputAt E h ∘ E.anchors.point ∘ t) (I.indexAt E h ∘ t)) :
    ∃ (E' : Endpoint source) (g : I'.Earlier E') (v : ℕ → ℕ) (steps : List Instruction), StrictMono v ∧
      E.ComparedFieldsAt E' (E.anchors.point ∘ (t ∘ v)) (t ∘ v) ∧
      E'.instructions = I'.instructions ++ steps ∧ SelectExpanded (E.instructions.drop I.path.length) steps ∧
      InputMapsAlong h g ∧ I'.indexAt E' g = v := by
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
      ∃ (V' : Endpoint source) (g : I'.Earlier V') (v : ℕ → ℕ) (steps : List Instruction), StrictMono v ∧
        (old j).ComparedFieldsAt V' ((old j).inputAt E (after j) ∘ E.anchors.point ∘ (t ∘ v))
          ((old j).indexAt E (after j) ∘ (t ∘ v)) ∧
        V'.instructions = I'.instructions ++ steps ∧ SelectExpanded (tail.take j) steps ∧
        InputMapsAlong (prior j hj) g ∧ I'.indexAt V' g = v := by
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
      exact ⟨I',g,id,[],strictMono_id,baseSel eq (after 0),by simp,.nil,baseMap eq (prior 0 hj),I'.indexAt_refl _⟩
    | succ j ih =>
      have hj' : j < tail.length := by omega
      let i := tail[j]
      have readTail : tail[j]? = some i := List.getElem?_eq_getElem hj'
      have read : E.instructions[I.path.length+j]? = some i := by
        simpa only [tail,List.getElem?_drop,Nat.add_comm] using readTail
      have step : (old j).Earlier (old (j+1)) := Endpoint.EachStep.earlier E _ _ read
      have replay := stepsReplay _ _ (by omega) read
      obtain ⟨V',g,v,steps,hv,sel,list,expansion,maps,tick⟩ := ih (by omega)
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
      refine ⟨W',g'',v ∘ u,steps ++ extra ++ [i],hv.comp hu,sel',?_,?_,totalMap,?_⟩
      · simp only [list',list,List.append_assoc]
      · rw [List.take_succ,readTail,Option.toList_some]
        exact expansion.snoc extra all i
      · rw [Endpoint.indexAt_trans g g',tick,tick']
  obtain ⟨E',g,v,steps,hv,sel,list,expansion,maps,tick⟩ := run tail.length le_rfl
  have eq : old tail.length = E := by change E.atStep (I.path.length+tail.length)=E; rw [← length,E.atStep_length]
  refine ⟨E',g,v,steps,hv,?_,list,?_,?_,tick⟩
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

/-- Actual fresh replay when the cuts in the source suffix have their
literal room-admission receipts. The other steps are unconditional. -/
theorem Earlier.replay_compared (h : I.Earlier E) (calculus : Packages.FormulaPacketClosure source)
    (narrow : LiteralNarrowReplay source) (t : ℕ → ℕ) (ht : StrictMono t)
    (regimes : ∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
      ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ t))
    (start : I.ComparedFieldsAt I' (I.inputAt E h ∘ E.anchors.point ∘ t) (I.indexAt E h ∘ t)) :
    ∃ (E' : Endpoint source) (g : I'.Earlier E') (v : ℕ → ℕ) (steps : List Instruction), StrictMono v ∧
      E.ComparedFieldsAt E' (E.anchors.point ∘ (t ∘ v)) (t ∘ v) ∧
      E'.instructions = I'.instructions ++ steps ∧ SelectExpanded (E.instructions.drop I.path.length) steps ∧
      InputMapsAlong h g ∧ I'.indexAt E' g = v :=
  h.replay_compared_steps (fun j i _ read => E.each_compared_along calculus narrow j i read) t ht regimes start

/-- When all the actual suffix instructions are different from product
cuts, none of the extra cut-admission receipts are required. -/
theorem Earlier.replay_compared_no_cuts (h : I.Earlier E) (calculus : Packages.FormulaPacketClosure source)
    (noCuts : ∀ {n k : ℕ} (O : Set (Space n)) (W : Set (Space k)),
      Instruction.narrow O W ∉ E.instructions.drop I.path.length)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (regimes : ∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
      ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ t))
    (start : I.ComparedFieldsAt I' (I.inputAt E h ∘ E.anchors.point ∘ t) (I.indexAt E h ∘ t)) :
    ∃ (E' : Endpoint source) (g : I'.Earlier E') (v : ℕ → ℕ) (steps : List Instruction), StrictMono v ∧
      E.ComparedFieldsAt E' (E.anchors.point ∘ (t ∘ v)) (t ∘ v) ∧
      E'.instructions = I'.instructions ++ steps ∧ SelectExpanded (E.instructions.drop I.path.length) steps ∧
      InputMapsAlong h g ∧ I'.indexAt E' g = v := by
  apply h.replay_compared_steps _ t ht regimes start
  intro j i le read
  apply (E.each_actual j i read).comparedAlong calculus
  rintro ⟨n,k,O,W,rfl⟩
  apply (noCuts O W).elim
  apply List.mem_of_getElem?
  rw [List.getElem?_drop,show I.path.length + (j-I.path.length) = j by omega]
  exact read

private theorem SelectDrop.discard_many {old new : List Instruction} (h : SelectDrop old new)
    (extra : List Instruction) (all : ∀ j ∈ extra, j = .select) : SelectDrop old (new ++ extra) := by
  induction extra using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton extra i ih =>
    have eq := all i (by simp)
    subst i
    rw [← List.append_assoc]
    exact (ih (fun j hj => all j (by simp [hj]))).discard

/-- Every inserted selection of the freshly calculated suffix can be
identified as one of the designated omitted instructions. -/
theorem SelectExpanded.drop {old new : List Instruction} (h : SelectExpanded old new) : SelectDrop old new := by
  induction h with
  | nil => exact .nil
  | snoc _ extra all i ih => exact (ih.discard_many extra all).keep i

#print axioms Earlier.replay_compared_steps
#print axioms Earlier.replay_compared
#print axioms Earlier.replay_compared_no_cuts
#print axioms SelectExpanded.drop

end Hilbert16.CleanRoom.Endpoint
