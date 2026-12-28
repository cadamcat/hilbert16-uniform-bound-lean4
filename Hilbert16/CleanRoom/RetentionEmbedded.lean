import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
/-! # The assigned scalar names in a synchronized retest

A one-for-one retest has the same number of stores at every matched
position. Its ordered scalar map therefore gives the original index
cast, including the scalar written at each matched store.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:254–269`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Position

variable {N M : ℕ}

theorem scalarStores_append (ps qs : List (Position source N)) :
    scalarStores (ps++qs)=scalarStores ps+scalarStores qs := by
  simp [scalarStores,List.map_append,List.sum_append]

theorem scalarStores_take_le (ps : List (Position source N)) (i : ℕ) :
    scalarStores (ps.take i)≤scalarStores ps := by
  have eq := scalarStores_append (ps.take i) (ps.drop i)
  rw [List.take_append_drop] at eq
  omega


end Position

namespace Endpoint

variable {E : Endpoint source} {i : ℕ} {p : Position source (E.n+E.k)}

/-- The stores before an actual position are the stores of the
endpoint immediately before that instruction. -/
theorem scalarStores_before (read : E.path[i]?=some p) :
    Position.scalarStores (E.path.take i)=p.before.d := by
  have mem := List.mem_of_getElem? read
  have len := E.ordered i p read
  have paths : E.path.take i = p.before.path.map (fun q =>
       (⟨q.before,q.instruction,q.input ∘ p.input,q.index ∘ p.index⟩ : Position source (E.n+E.k))) := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < i
    · have hq : j < p.before.path.length := len.symm ▸ hj
      obtain ⟨q,readQ⟩ : ∃ q, p.before.path[j]?=some q := ⟨_,List.getElem?_eq_getElem hq⟩
      let r : Position source (E.n+E.k) := ⟨q.before,q.instruction,q.input ∘ p.input,q.index ∘ p.index⟩
      have memR : r∈E.path := E.composed p mem q (List.mem_of_getElem? readQ)
      obtain ⟨l,readR⟩ := List.mem_iff_getElem?.mp memR
      have eq : j=l := (p.before.ordered j q readQ).symm.trans (E.ordered l r readR)
      subst l
      rw [List.getElem?_take_of_lt hj,readR,List.getElem?_map,readQ]
      rfl
    · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),List.getElem?_map,
        List.getElem?_eq_none (by omega)]
      rfl
  rw [paths,← p.before.scalarStores]
  simp [Position.scalarStores,List.map_map,Function.comp_def]

/-- An earlier prefix has no more slots. -/
theorem Earlier.d_le {D E : Endpoint source} (h : D.Earlier E) : D.d ≤ E.d := by
  rcases h with rfl | ⟨p,hp,rfl⟩
  · exact le_rfl
  obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp hp
  rw [← Endpoint.scalarStores_before read,← E.scalarStores]
  exact Position.scalarStores_take_le E.path i

end Endpoint

#print axioms Endpoint.scalarStores_before
#print axioms Endpoint.Earlier.d_le

namespace Retention.PairedPaths

/-- The synchronized list relation is a special case of the ordered
list relation with quiet gaps. -/
theorem ofForall₂ {α β : Type*} {R : α → β → Prop} {Q : β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) : PairedPaths R Q xs ys := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .pair h ih

/-- If the matched elements have equal weight and all skipped elements
have zero weight, the two ordered lists have the same total weight. -/
theorem sum_eq {α β : Type*} {R : α → β → Prop} {Q : β → Prop}
    {xs : List α} {ys : List β} (h : PairedPaths R Q xs ys)
    (f : α → ℕ) (g : β → ℕ) (weights : ∀ x y, R x y → f x = g y)
    (quietWeights : ∀ y ∈ ys, Q y → g y = 0) : (xs.map f).sum = (ys.map g).sum := by
  induction h with
  | nil => rfl
  | @pair x y xs ys rel rest ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [weights x y rel,ih (fun z hz => quietWeights z (List.mem_cons_of_mem _ hz))]
  | @quiet y xs ys rel rest ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [quietWeights y List.mem_cons_self rel,zero_add,
      ih (fun z hz => quietWeights z (List.mem_cons_of_mem _ hz))]

#print axioms ofForall₂
#print axioms sum_eq

end Retention.PairedPaths

namespace Retention

variable {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}

/-- A synchronized recipe is an embedded recipe with no additional
stored names. Its possible first selection is quiet. -/
theorem chronological.embedded (h : p.chronological sub) : p.EmbeddedSteps sub := by
  have count := h.count
  obtain ⟨_,_,skip,bound,selected,steps⟩ := h
  have storePair : List.Forall₂ (fun (old : Position source (E.n+E.k)) (new : Position source (D.n+D.k)) =>
      old.instruction.scalarStores=new.instruction.scalarStores)
      E.path (D.path.drop skip) := by
    apply steps.imp
    rintro old new ⟨g,t,stage,ins,step,_,_⟩
    exact Retention.step.scalarStores g step
  have dropped (j : ℕ) : Position.scalarStores (D.path.take (skip+j)) =
      Position.scalarStores ((D.path.drop skip).take j) := by
    rcases Nat.eq_zero_or_pos skip with rfl | pos
    · simp
    have one : skip=1 := by omega
    obtain first := selected one
    rw [one]
    unfold Endpoint.instructions at first
    cases path : D.path with
    | nil => simp [path] at first
    | cons q qs =>
      rw [path] at first
      simp only [List.map_cons,List.getElem?_cons_zero,Option.some.injEq] at first
      rw [Nat.add_comm 1 j]
      simp [Position.scalarStores,first,Instruction.scalarStores]
  unfold EmbeddedSteps
  have pair : List.Forall₂ (fun (old : Position source (E.n+E.k)) (new : Position source (D.n+D.k)) =>
      ∃ (g : Retention old.before new.before) (s : ℕ → ℕ), g.SameStage s ∧ p.sameInsertion g ∧
        g.step old.instruction new.instruction ∧
        (∀ i : Fin (old.before.d+1), ∃ j : Fin (E.d+1),
          j.val=i.val ∧ (p.slot j).val=(g.slot i).val) ∧
        (match old.instruction with
         | .absorb _ => ∃ j : Fin (E.d+1), j.val=old.before.d+1 ∧ (p.slot j).val=new.before.d+1
         | _ => True) ∧
        (∀ᶠ a in atTop, s (new.index a) = old.index (sub a)) ∧
        ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D.anchors.point a),
          g.project (new.input x) = old.input (p.project x)) E.path (D.path.drop skip) := by
    have exactPairs := List.forall₂_iff_get.mp steps
    refine List.forall₂_of_length_eq_of_get exactPairs.1 ?_
    intro i hi hj
    let old := E.path.get ⟨i,hi⟩
    let new := (D.path.drop skip).get ⟨i,hj⟩
    obtain ⟨g,t,stage,ins,step,clock,maps⟩ := exactPairs.2 i hi hj
    have oldGet : E.path[i]?=some old := List.getElem?_eq_getElem hi
    have newGet : D.path[skip+i]?=some new := by
      rw [← List.getElem?_drop,List.getElem?_eq_getElem hj]
      rfl
    have eqStores := Position.scalarStores_steps (List.forall₂_take i storePair)
    have oldCount := Endpoint.scalarStores_before oldGet
    have newCount := Endpoint.scalarStores_before newGet
    rw [← dropped i,oldCount,newCount] at eqStores
    have beforeCount : old.before.d ≤ E.d := by
      rw [← oldCount,← E.scalarStores]
      exact Position.scalarStores_take_le E.path i
    refine ⟨g,t,stage,ins,step,?_,?_,clock,maps⟩
    · intro l
      let j : Fin (E.d+1) := Fin.castLE (Nat.succ_le_succ beforeCount) l
      refine ⟨j,rfl,?_⟩
      simp only [p.slot_eq_cast count,g.slot_eq_cast eqStores,Fin.val_cast]
      rfl
    · cases name : old.instruction with
      | absorb f =>
        have added : old.before.d+1 ≤ E.d := by
          have take := Position.scalarStores_take_le E.path (i+1)
          rw [List.take_succ_eq_append_getElem hi,Position.scalarStores_append] at take
          change Position.scalarStores (E.path.take i)+old.instruction.scalarStores ≤ Position.scalarStores E.path at take
          rw [oldCount,name,Instruction.scalarStores,E.scalarStores] at take
          exact take
        let j : Fin (E.d+1) := ⟨old.before.d+1,by omega⟩
        refine ⟨j,rfl,?_⟩
        rw [p.slot_eq_cast count,Fin.val_cast]
        exact congrArg Nat.succ eqStores
      | affine => trivial
      | passive => trivial
      | restrict => trivial
      | solve => trivial
      | narrow => trivial
      | select => trivial
      | adjust => trivial
  have embedded := PairedPaths.ofForall₂ (Q := fun new : Position source (D.n+D.k) =>
    p.quietWithNames new.instruction ∨ new.instruction = .adjust) pair
  rcases Nat.eq_zero_or_pos skip with rfl | pos
  · exact embedded
  have one : skip=1 := by omega
  obtain first := selected one
  rw [one] at embedded
  unfold Endpoint.instructions at first
  cases path : D.path with
  | nil => simp [path] at first
  | cons q qs =>
    rw [path] at first
    simp only [List.map_cons,List.getElem?_cons_zero,Option.some.injEq] at first
    simp only [path,List.drop_succ_cons,List.drop_zero] at embedded
    exact .quiet (.inl (by simp [quietWithNames,quiet,first])) embedded

/-- Extra selections and room restrictions add no scalar names, so an
embedded replay with no extra stores has the same scalar count. -/
theorem EmbeddedSteps.count_of_no_extra_stores (h : p.EmbeddedSteps sub)
    (noExtra : ∀ z ∈ D.path, p.quietWithNames z.instruction → z.instruction.scalarStores = 0) :
    E.d = D.d := by
  have sum : Position.scalarStores E.path = Position.scalarStores D.path :=
    h.sum_eq (fun z => z.instruction.scalarStores) (fun z => z.instruction.scalarStores)
      (fun old new rel => by
        obtain ⟨g,t,_,_,step,_,_,_,_⟩ := rel
        exact Retention.step.scalarStores g step)
      (fun z hz extra => extra.elim (noExtra z hz) fun e => by rw [e]; rfl)
  exact E.scalarStores.symm.trans (sum.trans D.scalarStores)

/-- The embedding is the ordinary index cast whenever the matched
history has no extra stored scalars, even with extra room changes. -/
theorem Chronological.count_of_no_extra_stores (h : p.Chronological sub)
    (noExtra : ∀ z ∈ D.path, p.quietWithNames z.instruction → z.instruction.scalarStores = 0) :
    E.d = D.d := by
  rcases h.2.2 with plain | extended
  · exact (show p.chronological sub from ⟨h.1,h.2.1,plain⟩).count
  · exact extended.count_of_no_extra_stores noExtra

#print axioms EmbeddedSteps.count_of_no_extra_stores
#print axioms Chronological.count_of_no_extra_stores

#print axioms chronological.embedded

end Retention
end Hilbert16.CleanRoom
