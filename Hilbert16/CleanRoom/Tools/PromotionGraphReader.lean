import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.Tools.ResidualGraphOrder
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
/-! # The single normalized graph in the promotion chain contract

Enumerating the new dependent nodes in their scale order supplies
the algebraic fields of the actual residual derivative certificate.
Source: `05-elimination.tex:103–117,138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {m k l N : ℕ} {F : FlagSignature m k} {S : Set (Fin m)}
  {last : Option (Fin k)} {p : Promotion l m k}
  (graph : ResidualGraph F S last)

include graph

/-- The nonzero initial coefficient among the new scales is at the
first scale. The full chain may have no dependent node. -/
theorem soleChain_of_residualGraph {a : ℕ → Space N} {U : Set (Space N)} {ξ : Fin N}
    {background : Fin m → Space N → ℝ}
    (support : ∀ i, i ∉ S → p.exponent i ≠ 0 → ∀ j, j ∉ S → i ≤ j)
    (free : ∀ j, p.residual = .free j → last = some j)
    (remainder : ∀ j, p.residual = .bounded j → 0 < (residualNodes F S).card → p.remainder j.castSucc = 0)
    (background_edge : ∀ j, p.residual = .bounded j → ∀ i,
      Factors.used F p.exponent i → ¬ noBackgroundEdge a U ξ (background i) →
        i ∉ S ∧ ∀ l, l ∉ S → l ≤ i) :
    soleChain F p (residualOrder F S) a U ξ background True := by
  refine ⟨?_,?_,?_,remainder,?_⟩
  · intro j active
    by_contra h
    have hj : 0 < j.val := Nat.pos_of_ne_zero h
    let i : Fin (residualNodes F S).card := ⟨0,by omega⟩
    have order : i < j := hj
    exact (not_lt_of_ge (support _ (residualOrder_mem j).1 active _ (residualOrder_mem i).1))
      ((residualOrder F S).strictMono order)
  · intro i used j edge
    exact (residualOrder_edges graph).2 i used.1 j edge
  · intro j hj
    have ha := free j hj
    constructor
    · intro active
      by_contra h
      let i : Fin (residualNodes F S).card := ⟨0,Nat.pos_of_ne_zero h⟩
      have order := residualOrder_before_free graph ha i
      exact (not_lt_of_ge (support _ ((graph.1 j).mpr ha) active _ (residualOrder_mem i).1)) order
    · intro i used edge
      exact (residualOrder_free_edges graph ha).2 i used.1 edge
  · intro _ j hj i used edge
    obtain ⟨fresh,largest⟩ := background_edge j hj i used edge
    have present : i ∈ range (residualOrder F S) := by
      rw [range_residualOrder]
      exact ⟨fresh,used.1⟩
    obtain ⟨t,rfl⟩ := present
    refine ⟨t,rfl,?_⟩
    by_contra h
    let u : Fin (residualNodes F S).card := ⟨t.val+1,by omega⟩
    have order : t < u := by change t.val < t.val+1; omega
    exact (not_lt_of_ge (largest _ (residualOrder_mem u).1)) ((residualOrder F S).strictMono order)

/-- Unit normalization of the initial exponent and of every edge
supplies the coefficient part of the residual chain. -/
theorem residualGraph_unit_edges
    (firstUnit : ∀ i, i ∉ S → (∀ j, j ∉ S → i ≤ j) → |p.exponent i| = 1)
    (free : ∀ j, p.residual = .free j → last = some j) :
    (∀ i : Fin (residualNodes F S).card, i.val = 0 → |p.exponent (residualOrder F S i)| = 1) ∧
    (∀ i j : Fin (residualNodes F S).card, j.val = i.val+1 →
      |F.coefficient (residualOrder F S i) (residualOrder F S j)| = 1) ∧
    (∀ j, p.residual = .free j →
      ((residualNodes F S).card = 0 → |p.exponent (F.freeNode j)| = 1) ∧
      ∀ i : Fin (residualNodes F S).card, i.val+1 = (residualNodes F S).card →
        |F.coefficient (residualOrder F S i) (F.freeNode j)| = 1) := by
  refine ⟨?_,(residualOrder_edges graph).1,?_⟩
  · intro i hi
    apply firstUnit _ (residualOrder_mem i).1
    intro j fresh
    by_cases dep : j ∉ range F.freeNode
    · have h : j ∈ range (residualOrder F S) := by rw [range_residualOrder]; exact ⟨fresh,dep⟩
      obtain ⟨q,rfl⟩ := h
      exact (residualOrder F S).monotone (by change i.val ≤ q.val; omega)
    · have mem : j ∈ range F.freeNode := not_not.mp dep
      obtain ⟨q,rfl⟩ := mem
      exact (residualOrder_before_free graph ((graph.1 q).mp fresh) i).le
  · intro j hj
    have ha := free j hj
    refine ⟨?_,(residualOrder_free_edges graph ha).1⟩
    intro empty
    apply firstUnit _ ((graph.1 j).mpr ha)
    intro i fresh
    by_cases dep : i ∉ range F.freeNode
    · have h : i ∈ range (residualOrder F S) := by rw [range_residualOrder]; exact ⟨fresh,dep⟩
      obtain ⟨q,_⟩ := h
      have := q.isLt
      omega
    · obtain ⟨a,rfl⟩ := not_not.mp dep
      rw [Option.some.inj (ha.symm.trans ((graph.1 a).mp fresh))]

#print axioms soleChain_of_residualGraph
#print axioms residualGraph_unit_edges

end Hilbert16.CleanRoom
