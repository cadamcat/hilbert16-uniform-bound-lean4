import Hilbert16.FlagSequences.FreeNodeCounts
/-!
# Inserting a logarithm without changing old scales

Elimination of a selected free logarithm produces either one convergent
ordinary residual or one positive free scale of size bounded by the logarithm.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A logarithm insertion whose additional nodes are all free residuals. -/
structure FreeResidualInsertion {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k) extends LogarithmInsertion A selected where
  new_free : ∀ j, j ∉ Set.range oldNode → j ∈ Set.range signature.freeNode
  dimension_balance : ordinaryCount + freeCount = n + k

end Hilbert16.FlagSequences

namespace Hilbert16.Blueprint.Packages

end Hilbert16.Blueprint.Packages
