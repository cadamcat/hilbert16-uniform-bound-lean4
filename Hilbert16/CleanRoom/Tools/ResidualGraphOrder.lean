import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
/-! # Ordering the new dependent nodes of a single residual

The ordered enumeration of the new dependent nodes converts the
residual graph into the chain read by the logarithmic derivative.
Source: `05-elimination.tex:138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagSequences

open Set Hilbert16.Blueprint Classical

variable {m k : ℕ} {F : FlagSignature m k} {S : Set (Fin m)}
  {last : Option (Fin k)} (graph : ResidualGraph F S last)

/-- The newly introduced dependent nodes, excluding the possible
final independent residual. -/
def residualNodes (F : FlagSignature m k) (S : Set (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i => i ∉ S ∧ i ∉ range F.freeNode

theorem mem_residualNodes (i : Fin m) : i ∈ residualNodes F S ↔ i ∉ S ∧ i ∉ range F.freeNode := by
  simp [residualNodes]

/-- The scale order is the strict order required in the residual
chain certificate. -/
def residualOrder (F : FlagSignature m k) (S : Set (Fin m)) : Fin (residualNodes F S).card ↪o Fin m :=
  (residualNodes F S).orderEmbOfFin rfl

theorem residualOrder_mem (i : Fin (residualNodes F S).card) :
    residualOrder F S i ∉ S ∧ residualOrder F S i ∉ range F.freeNode :=
  (mem_residualNodes _).mp ((residualNodes F S).orderEmbOfFin_mem rfl i)

theorem range_residualOrder : range (residualOrder F S) = {i | i ∉ S ∧ i ∉ range F.freeNode} := by
  rw [residualOrder,Finset.range_orderEmbOfFin]
  ext i
  exact mem_residualNodes i

include graph

/-- When present, the free end follows every newly dependent node. -/
theorem residualOrder_before_free {a : Fin k} (ha : last = some a)
    (i : Fin (residualNodes F S).card) : residualOrder F S i < F.freeNode a := by
  have h := residualOrder_mem (F := F) (S := S) i
  exact lt_of_le_of_ne (graph.2.1 a ha _ h.1) (fun e => h.2 ⟨a,e.symm⟩)

/-- Consecutive dependent chain nodes are consecutive even among all
new nodes, since a new free residual can only occur at the end. -/
theorem residualOrder_next {i j : Fin (residualNodes F S).card} (adj : j.val = i.val+1) :
    nextAdded S (residualOrder F S i) (residualOrder F S j) := by
  have hi := residualOrder_mem (F := F) (S := S) i
  have hj := residualOrder_mem (F := F) (S := S) j
  refine ⟨hi.1,hj.1,(residualOrder F S).strictMono (by omega),?_⟩
  intro l before after
  by_contra fresh
  have dep : l ∉ range F.freeNode := by
    rintro ⟨a,rfl⟩
    have ha := (graph.1 a).mp fresh
    exact (not_lt_of_ge (graph.2.1 a ha _ hj.1)) after
  have mem : l ∈ range (residualOrder F S) := by rw [range_residualOrder]; exact ⟨fresh,dep⟩
  obtain ⟨t,rfl⟩ := mem
  have less := (residualOrder F S).lt_iff_lt.mp before
  have more := (residualOrder F S).lt_iff_lt.mp after
  omega

/-- Between two adjacent dependent nodes no other dependent node
can occur. -/
theorem residualOrder_succ {i j : Fin (residualNodes F S).card}
    (adj : nextAdded S (residualOrder F S i) (residualOrder F S j)) : j.val = i.val+1 := by
  have order := (residualOrder F S).lt_iff_lt.mp adj.2.2.1
  by_contra h
  have ht : i.val+1 < (residualNodes F S).card := by omega
  let t : Fin (residualNodes F S).card := ⟨i.val+1,ht⟩
  have before : i < t := by change i.val < i.val+1; omega
  have after : t < j := by change i.val+1 < j.val; omega
  exact (residualOrder_mem (F := F) (S := S) t).1
    (adj.2.2.2 _ ((residualOrder F S).strictMono before) ((residualOrder F S).strictMono after))

/-- All the edges between dependent residual-chain nodes have
unit modulus; any nonzero incoming coefficient is from the unique
preceding chain node. -/
theorem residualOrder_edges :
    (∀ i j : Fin (residualNodes F S).card, j.val = i.val+1 →
      |F.coefficient (residualOrder F S i) (residualOrder F S j)| = 1) ∧
    (∀ u, u ∉ range F.freeNode → ∀ j : Fin (residualNodes F S).card,
      F.coefficient u (residualOrder F S j) ≠ 0 →
      ∃ i : Fin (residualNodes F S).card, u = residualOrder F S i ∧ i.val+1 = j.val) := by
  constructor
  · intro i j adj
    exact (graph.2.2 _ _ (residualOrder_mem i).2 (residualOrder_mem j).1).1 (residualOrder_next graph adj)
  · intro u dep j ne
    have adj : nextAdded S u (residualOrder F S j) := by
      by_contra h
      exact ne ((graph.2.2 _ _ dep (residualOrder_mem j).1).2 h)
    have mem : u ∈ range (residualOrder F S) := by rw [range_residualOrder]; exact ⟨adj.1,dep⟩
    obtain ⟨i,rfl⟩ := mem
    exact ⟨i,rfl,(residualOrder_succ graph adj).symm⟩

/-- The last dependent chain node is the only one with a nonzero
edge into the final free residual. -/
theorem residualOrder_free_edges {a : Fin k} (ha : last = some a) :
    (∀ i : Fin (residualNodes F S).card, i.val+1 = (residualNodes F S).card →
      |F.coefficient (residualOrder F S i) (F.freeNode a)| = 1) ∧
    (∀ u, u ∉ range F.freeNode → F.coefficient u (F.freeNode a) ≠ 0 →
      ∃ i : Fin (residualNodes F S).card, u = residualOrder F S i ∧ i.val+1 = (residualNodes F S).card) := by
  have fresh := (graph.1 a).mpr ha
  constructor
  · intro i hi
    have dep := residualOrder_mem (F := F) (S := S) i
    apply (graph.2.2 _ _ dep.2 fresh).1
    refine ⟨dep.1,fresh,residualOrder_before_free graph ha i,?_⟩
    intro l before after
    by_contra new
    have ldep : l ∉ range F.freeNode := by
      rintro ⟨b,rfl⟩
      have eq := Option.some.inj (((graph.1 b).mp new).symm.trans ha)
      rw [eq] at after
      exact lt_irrefl _ after
    have mem : l ∈ range (residualOrder F S) := by rw [range_residualOrder]; exact ⟨new,ldep⟩
    obtain ⟨j,rfl⟩ := mem
    have order := (residualOrder F S).lt_iff_lt.mp before
    omega
  · intro u dep ne
    have adj : nextAdded S u (F.freeNode a) := by
      by_contra h
      exact ne ((graph.2.2 _ _ dep fresh).2 h)
    have mem : u ∈ range (residualOrder F S) := by rw [range_residualOrder]; exact ⟨adj.1,dep⟩
    obtain ⟨i,rfl⟩ := mem
    refine ⟨i,rfl,?_⟩
    by_contra h
    let j : Fin (residualNodes F S).card := ⟨i.val+1,by omega⟩
    have before : i < j := by change i.val < i.val+1; omega
    exact (residualOrder_mem (F := F) (S := S) j).1
      (adj.2.2.2 _ ((residualOrder F S).strictMono before) (residualOrder_before_free graph ha j))

#print axioms residualOrder_edges
#print axioms residualOrder_free_edges

end Hilbert16.FlagSequences
