import Hilbert16.Preparation.Statements
/-!
# Projection of analytic graph partitions

A cylindrical analytic partition of a single-valued graph projects
to a partition of its parameter base with the same number of cells.
-/

namespace Hilbert16.Preparation

/-- Functional graph partitions project with their cell count and projected cell identities. -/
def GraphPartitionProjection : Prop :=
  ∀ (n : ℕ) (S : Set (Space (n + 1))) (D : AnalyticCellPartition S)
    (f : Space n → ℝ),
    (∀ z ∈ S, z (Fin.last n) = f (Fin.init z)) →
      ∃ E : AnalyticCellPartition (parameterBase S), E.count = D.count ∧
        ∀ i, ∃ j, E.cell i = parameterBase (D.cell j)

end Hilbert16.Preparation
