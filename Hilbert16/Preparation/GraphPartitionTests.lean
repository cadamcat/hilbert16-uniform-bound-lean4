import Hilbert16.Preparation.GraphCellAnalyticity
import Hilbert16.Preparation.GraphCellDescent
import Hilbert16.Preparation.GraphProjectionStatement
import Hilbert16.Preparation.Statements
/-!
# Analytic tests on projected graph partitions

Projection of a partition of a single-valued graph preserves the
analyticity of its graph function and the analyticity and constant
signs of functions depending only on the initial coordinates.
-/

namespace Hilbert16.Preparation

open Set

/-- Graph-partition projection retains analytic functions, signs,
cell counts and the identities of the projected parent cells. -/
theorem AnalyticCellPartition.exists_graph_projection_with_signs
    (hproj : GraphPartitionProjection)
    {n N : ℕ} {S : Set (Space (n + 1))}
    (D : AnalyticCellPartition S) (f : Space n → ℝ)
    (hgraph : ∀ z ∈ S, z (Fin.last n) = f (Fin.init z))
    (g : Fin N → Space n → ℝ)
    (hg : ∀ c j, AnalyticOn ℝ (fun z => g j (Fin.init z)) (D.cell c) ∧
      HasConstantSign (fun z => g j (Fin.init z)) (D.cell c)) :
    ∃ E : AnalyticCellPartition (parameterBase S),
      E.count = D.count ∧
      (∀ i, ∃ j, E.cell i = parameterBase (D.cell j)) ∧
      (∀ i, AnalyticOn ℝ f (E.cell i)) ∧
      ∀ i j, AnalyticOn ℝ (g j) (E.cell i) ∧
        HasConstantSign (g j) (E.cell i) := by
  obtain ⟨E, hcount, hparent⟩ := hproj n S D f hgraph
  have hgraphCell (j : Fin D.count) :
      ∀ z ∈ D.cell j, z (Fin.last n) = f (Fin.init z) := by
    intro z hz
    exact hgraph z ((D.cover z).mpr ⟨j, hz⟩)
  refine ⟨E, hcount, hparent, ?_, ?_⟩
  · intro i
    obtain ⟨j, hj⟩ := hparent i
    rw [hj]
    exact (D.analyticCell j).analyticOn_of_graph f (hgraphCell j)
  · intro i k
    obtain ⟨j, hj⟩ := hparent i
    rw [hj]
    exact ⟨(D.analyticCell j).analyticOn_of_init_of_graph f (hgraphCell j) (g k)
      (hg j k).1, (hg j k).2.of_init⟩

end Hilbert16.Preparation
