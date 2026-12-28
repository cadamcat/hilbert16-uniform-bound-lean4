import Hilbert16.Preparation.GraphPartitionTests
import Hilbert16.Preparation.GraphProjections
import Hilbert16.Preparation.Statements
/-!
# Compatibility and signs under graph projection

Compatibility with sets depending only on the initial coordinates
descends to parameter bases. On a single-valued graph, the sign of
the last coordinate descends to the sign of the graph function.
-/

namespace Hilbert16.Preparation

open Set

/-- Compatibility with an initial-coordinate pullback descends to the parameter base. -/
theorem parameterBase_compatible_of_init
    {n : ℕ} {C : Set (Space (n + 1))} {A : Set (Space n)}
    (hC : C ⊆ {z | Fin.init z ∈ A} ∨ Disjoint C {z | Fin.init z ∈ A}) :
    parameterBase C ⊆ A ∨ Disjoint (parameterBase C) A := by
  rcases hC with hsub | hdis
  · left
    rintro p ⟨u, hu⟩
    simpa only [mem_setOf_eq, Fin.init_snoc] using hsub hu
  · right
    apply Set.disjoint_left.mpr
    rintro p ⟨u, hu⟩ hp
    apply hdis.notMem_of_mem_left hu
    simpa only [mem_setOf_eq, Fin.init_snoc] using hp

/-- Last-coordinate signs on a graph give signs of its function on the parameter base. -/
theorem HasConstantSign.of_last_of_graph
    {n : ℕ} {C : Set (Space (n + 1))} {f : Space n → ℝ}
    (hg : HasConstantSign (fun z => z (Fin.last n)) C)
    (hgraph : ∀ z ∈ C, z (Fin.last n) = f (Fin.init z)) :
    HasConstantSign f (parameterBase C) := by
  have hvalue (p : Space n) (u : ℝ) (hu : Fin.snoc p u ∈ C) : u = f p := by
    simpa only [Fin.snoc_last, Fin.init_snoc] using hgraph _ hu
  rcases hg with hneg | hzero | hpos
  · exact Or.inl (fun p ⟨u, hu⟩ => by
      simpa only [Fin.snoc_last, hvalue p u hu] using hneg (Fin.snoc p u) hu)
  · exact Or.inr (Or.inl (fun p ⟨u, hu⟩ => by
      simpa only [Fin.snoc_last, hvalue p u hu] using hzero (Fin.snoc p u) hu))
  · exact Or.inr (Or.inr (fun p ⟨u, hu⟩ => by
      simpa only [Fin.snoc_last, hvalue p u hu] using hpos (Fin.snoc p u) hu))

/-- Partitions with projected parent-cell identities retain compatibility
with every supplied family of initial-coordinate sets. -/
theorem AnalyticCellPartition.compatible_of_projected_parents
    {n M : ℕ} {S : Set (Space (n + 1))}
    (D : AnalyticCellPartition S)
    (E : AnalyticCellPartition (parameterBase S))
    (hparent : ∀ i, ∃ j, E.cell i = parameterBase (D.cell j))
    (A : Fin M → Set (Space n))
    (hcompat : ∀ c i, D.cell c ⊆ {z | Fin.init z ∈ A i} ∨
      Disjoint (D.cell c) {z | Fin.init z ∈ A i}) :
    ∀ c i, E.cell c ⊆ A i ∨ Disjoint (E.cell c) (A i) := by
  intro c i
  obtain ⟨j, hj⟩ := hparent c
  rw [hj]
  exact parameterBase_compatible_of_init (hcompat j i)

end Hilbert16.Preparation
