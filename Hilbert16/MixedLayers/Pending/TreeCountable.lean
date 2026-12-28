import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Ordered mixed trees are countable
-/

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. The map `T ↦ ⟨T.eventCount, T.index, T.children⟩` into
`Σ r, (Fin r → MixedFastIndex S) × (Fin r → List (Option (Fin r)))` is injective (the remaining fields are proofs;
structure extensionality with `Fin` casts / `Sigma.ext` and `HEq`, as `MixedForest`'s instance in ForestSplit.lean), and
the target is countable (`Sigma`, `Pi` over finite domains with countable codomains, `List`, `Option`). -/
/-- Ordered mixed trees form a countable type. -/
instance orderedMixedTree_countable (S : MixedSpec) : Countable (OrderedMixedTree S) := by
  -- The code (event count, event indices, children lists) is injective, and its target is countable.
  refine Function.Injective.countable (f := fun T : OrderedMixedTree S =>
    (⟨T.eventCount, T.index, T.children⟩ :
      Σ r : ℕ, (Fin r → MixedFastIndex S) × (Fin r → List (Option (Fin r))))) ?_
  rintro ⟨r, hr, i, c, h1, h2, h3, h4⟩ ⟨r', hr', i', c', h1', h2', h3', h4'⟩ h
  simp only [Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

end Hilbert16.MixedLayers
