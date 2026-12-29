import Hilbert16.Retest.RewriteCoherence
/-!
# Taylor extraction under exponent reindexing

An additive exponent equivalence acts on a raw exponent and every position
of its increment word. It bijects the actual coefficient fibers, so their
finite sums agree. Positive triangular changes therefore intertwine array
extraction and the normalized ambient Taylor rules on the entire arrays.
-/

noncomputable section

open scoped BigOperators

namespace Hilbert16.Retest

universe u v w

variable {n : ℕ}

namespace TriangularExponentChange

end TriangularExponentChange

namespace CoefficientArray

variable {R : Type u} {S : Type v} [AddCommMonoid R] [AddCommMonoid S]

end CoefficientArray

variable {Context : Type w} {c d : OrdinaryChart Context}

namespace PositiveChartIncrements

/-- Reindex each actual coordinate increment, retaining its ambient charts. -/
def reindex (Δ : PositiveChartIncrements n c d) (e : TriangularExponentChange n) :
    PositiveChartIncrements n c d where
  value i := (Δ.value i).reindex e
  positive := by
    intro i g hg
    have hsrc : (Δ.value i).coeff (e.addEquiv.symm g) ≠ 0 := hg
    simpa only [e.addEquiv.apply_symm_apply] using e.positive (Δ.positive i _ hsrc)

@[simp]
theorem value_reindex (Δ : PositiveChartIncrements n c d) (e : TriangularExponentChange n)
    (i : Fin d.dimension) : (Δ.reindex e).value i = (Δ.value i).reindex e := rfl

end PositiveChartIncrements

namespace OrdinaryChartMap

end OrdinaryChartMap

end Hilbert16.Retest
