import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
/-! # The maps and indices in an initial portion of a calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U E : Endpoint source}

/-- Taking an initial portion of the final path retains exactly the
positions of that earlier stage, with their maps and clocks composed
with the remaining suffix. -/
theorem Endpoint.Earlier.path_take_eq (h : U.Earlier E) :
    E.path.take U.path.length = U.path.map (fun p =>
      (⟨p.before, p.instruction, p.input ∘ U.inputAt E h,
        p.index ∘ U.indexAt E h⟩ : Position source (E.n + E.k))) := by
  rcases h with rfl | ⟨p,hp,rfl⟩
  · simp [Endpoint.inputAt, Endpoint.indexAt]
  rw [Endpoint.inputAt_before hp, Endpoint.indexAt_before hp]
  apply List.ext_getElem?
  intro i
  by_cases lt : i < p.before.path.length
  · obtain ⟨q,hq⟩ : ∃ q, p.before.path[i]? = some q :=
      ⟨_,List.getElem?_eq_getElem lt⟩
    let r : Position source (E.n+E.k) :=
      ⟨q.before,q.instruction,q.input ∘ p.input,q.index ∘ p.index⟩
    have mem : r ∈ E.path := E.composed p hp q (List.mem_of_getElem? hq)
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
    have same : i = j := by
      have pOrd := p.before.ordered i q hq
      have rOrd := E.ordered j r hj
      change q.before.path.length = j at rOrd
      omega
    subst j
    rw [List.getElem?_take_of_lt lt,hj,List.getElem?_map,hq]
    rfl
  · have len : p.before.path.length ≤ i := by omega
    rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_map,
      List.getElem?_eq_none len]
    rfl

#print axioms Endpoint.Earlier.path_take_eq

end Hilbert16.CleanRoom

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {X Y I J : Endpoint source}

/-- Matching positions in a retest also identifies their individual
stage comparisons, even before comparing the suffix input maps. -/
def StageReceipts (p : Retention Y J) (skip : ℕ) : Prop :=
  List.Forall₂ (fun old new =>
    ∃ (g : Retention old.before new.before) (s : ℕ → ℕ),
      g.SameStage s ∧ p.sameInsertion g ∧ g.step old.instruction new.instruction)
    Y.path (J.path.drop skip)

theorem chronological.stageReceipts {p : Retention Y J} {s : ℕ → ℕ}
    (h : p.chronological s) :
    ∃ skip ≤ 1, (skip = 1 → J.instructions[0]? = some .select) ∧ p.StageReceipts skip := by
  obtain ⟨_,_,skip,bound,selected,steps⟩ := h
  refine ⟨skip,bound,selected,?_⟩
  apply List.Forall₂.imp _ steps
  intro old new receipt
  obtain ⟨g,t,stage,ins,step,_,_⟩ := receipt
  exact ⟨g,t,stage,ins,step⟩

theorem StageReceipts.prefix {p : Retention Y J} {q : Retention X I} {skip : ℕ}
    (receipt : p.StageReceipts skip) (old : X.Earlier Y) (new : I.Earlier J)
    (same : p.sameInsertion q) (length : I.path.length = X.path.length + skip) :
    q.StageReceipts skip := by
  have cut := List.forall₂_take X.path.length receipt
  have right : (J.path.drop skip).take X.path.length = (J.path.take I.path.length).drop skip := by
    rw [List.drop_take,length,Nat.add_sub_cancel]
  rw [old.path_take_eq,right,new.path_take_eq,← List.map_drop] at cut
  have cut' := List.forall₂_map_right_iff.mp (List.forall₂_map_left_iff.mp cut)
  apply List.Forall₂.imp _ cut'
  intro oldPos newPos h
  obtain ⟨g,t,stage,ins,step⟩ := h
  exact ⟨g,t,stage,⟨ins.1.trans same.1.symm,ins.2.1.trans same.2.1.symm,
    ins.2.2.1,ins.2.2.2.trans same.2.2.2.symm⟩,step⟩

/-- The matching ancestor has the same insertion, a comparison of its
stages, and the same prefix instruction alignment. Its suffix maps to the
final charts agree locally on the final anchors. -/
theorem chronological.alignedAncestor {p : Retention Y J} {s : ℕ → ℕ}
    (chron : p.chronological s) (h : X.Earlier Y) :
    ∃ (I : Endpoint source) (before : I.Earlier J) (q : Retention X I) (t : ℕ → ℕ)
      (skip : ℕ), q.SameStage t ∧ p.sameInsertion q ∧ skip ≤ 1 ∧
      I.path.length = X.path.length + skip ∧ J.path.length = Y.path.length + skip ∧
      (skip = 1 → I.instructions[0]? = some .select) ∧ q.StageReceipts skip ∧
      (∀ᶠ a in atTop, t (I.indexAt J before a) = X.indexAt Y h (s a)) ∧
      ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (J.anchors.point a),
        q.project (I.inputAt J before x) = X.inputAt Y h (p.project x) := by
  obtain ⟨finalStage,pass,skip,bound,selected,steps⟩ := chron
  have receipt : p.StageReceipts skip := by
    apply List.Forall₂.imp _ steps
    rintro old new ⟨g,t,stage,ins,step,_,_⟩
    exact ⟨g,t,stage,ins,step⟩
  have full : J.path.length = Y.path.length + skip := by
    have eq := steps.length_eq
    rw [List.length_drop] at eq
    by_cases hs : skip ≤ J.path.length
    · omega
    · have one : skip = 1 := by omega
      have first := selected one
      have lt := (List.getElem?_eq_some_iff.mp first).choose
      simp [Endpoint.instructions] at lt
      omega
  rcases h with rfl | ⟨old,mem,rfl⟩
  · refine ⟨J,Or.inl rfl,p,s,skip,finalStage,⟨HEq.rfl,HEq.rfl,pass,rfl⟩,
      bound,full,full,selected,receipt,?_,?_⟩ <;> simp [Endpoint.indexAt,Endpoint.inputAt]
  obtain ⟨i,hi,hold⟩ := List.mem_iff_getElem.mp mem
  have rel := List.forall₂_iff_get.mp steps
  have hi' : i < (J.path.drop skip).length := rel.1 ▸ hi
  let new := (J.path.drop skip)[i]'hi'
  obtain ⟨q,t,same,insertion,_,clock,maps⟩ := rel.2 i hi hi'
  have getOld : Y.path[i]? = some old := by
    rw [List.getElem?_eq_getElem hi,hold]
  have getNew : J.path[skip+i]? = some new := by
    rw [← List.getElem?_drop, List.getElem?_eq_getElem hi']
  have present : new ∈ J.path := List.mem_of_getElem? getNew
  let before := Endpoint.before_earlier present
  have oldBefore := Endpoint.before_earlier mem
  have length : new.before.path.length = old.before.path.length + skip := by
    rw [J.ordered _ _ getNew, Y.ordered _ _ getOld]
    omega
  have first : skip = 1 → new.before.instructions[0]? = some .select := by
    intro eq
    have cut := before.instructions_eq
    rw [← cut, List.getElem?_take_of_lt (by omega : 0 < new.before.path.length)]
    exact selected eq
  subst old
  refine ⟨new.before,before,q,t,skip,same,insertion,bound,length,full,first,
    receipt.prefix oldBefore before insertion length,?_,?_⟩
  · rw [Endpoint.indexAt_before present, Endpoint.indexAt_before mem]
    exact clock
  · rw [Endpoint.inputAt_before present, Endpoint.inputAt_before mem]
    exact maps

#print axioms chronological.alignedAncestor

/-- Prefix syntax and the paired stage clocks suffice for the chronological
comparison once its local input-map identities are available on the
earlier chart. -/
theorem chronological.of_stageReceipts {q : Retention X I} {t : ℕ → ℕ} {skip : ℕ}
    (stage : q.SameStage t) (passive : q.Passive) (receipt : q.StageReceipts skip)
    (bound : skip ≤ 1) (selected : skip = 1 → I.instructions[0]? = some .select)
    (maps : ∀ (old : Position source (X.n+X.k)) (new : Position source (I.n+I.k)),
      old ∈ X.path → new ∈ I.path.drop skip →
      new.before.path.length = old.before.path.length + skip →
      ∀ (g : Retention old.before new.before) (t' : ℕ → ℕ),
        g.SameStage t' → q.sameInsertion g → g.step old.instruction new.instruction →
        ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (I.anchors.point a),
          g.project (new.input x) = old.input (q.project x)) :
    q.chronological t := by
  refine ⟨stage,passive,skip,bound,selected,?_⟩
  have pairs := List.forall₂_iff_get.mp receipt
  apply List.forall₂_of_length_eq_of_get pairs.1
  intro i hi hj
  let old := X.path.get ⟨i,hi⟩
  let new := (I.path.drop skip).get ⟨i,hj⟩
  have oldMem : old ∈ X.path := List.get_mem _ _
  have newMem : new ∈ I.path.drop skip := List.get_mem _ _
  obtain ⟨g,t',before,ins,step⟩ := pairs.2 i hi hj
  have oldGet : X.path[i]? = some old := List.getElem?_eq_getElem hi
  have newGet : I.path[skip+i]? = some new := by
    rw [← List.getElem?_drop, List.getElem?_eq_getElem hj] <;> rfl
  have aligned : new.before.path.length = old.before.path.length + skip := by
    rw [I.ordered _ _ newGet, X.ordered _ _ oldGet]
    omega
  refine ⟨g,t',before,ins,step,?_,maps old new oldMem newMem aligned g t' before ins step⟩
  have ref := SameStage.ancestor_clock before stage
    (Endpoint.before_earlier oldMem) (Endpoint.before_earlier (List.mem_of_mem_drop newMem))
  rw [Endpoint.indexAt_before oldMem, Endpoint.indexAt_before (List.mem_of_mem_drop newMem)] at ref
  exact ref

#print axioms StageReceipts.prefix
#print axioms chronological.of_stageReceipts

end Hilbert16.CleanRoom.Retention
