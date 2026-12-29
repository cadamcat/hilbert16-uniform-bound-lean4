import Hilbert16.Retest.ChartComposition
/-!
# Enlarging strict-positive increment alphabets

A common alphabet is the positive part of the additive closure of the
original increment support. Words containing a letter outside the actual
support have zero Taylor weight. Enlarging to a prefix-left-finite positive
alphabet therefore changes neither raw-array extraction nor ordinary
analytic Taylor coefficients.
-/

noncomputable section

open Filter
open scoped Topology BigOperators

namespace Hilbert16.Retest

universe u v

/-- The nonzero exponents in the additive closure of an alphabet. -/
def positiveClosureAlphabet {Γ : Type u} [AddCommMonoid Γ] (B : Set Γ) : Set Γ :=
  (AddSubmonoid.closure B : Set Γ) \ {0}

/-- Every exponent in the nonzero closure is strict positive. -/
theorem positiveClosureAlphabet_positive {Γ : Type u} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B : Set Γ} (hpos : ∀ b ∈ B, 0 < b) :
    ∀ g ∈ positiveClosureAlphabet B, 0 < g := by
  intro g hg
  have hn : g ≠ 0 := hg.2
  exact lt_of_le_of_ne (nonneg_of_mem_positiveClosure hpos hg.1) hn.symm

variable {n : ℕ}

/-- The common positive closure retains all successive-prefix finiteness
conditions, including for an infinite original alphabet. -/
theorem PrefixLeftFinite.positiveClosureAlphabet {B : Set (FlagExponent n)}
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b) :
    PrefixLeftFinite (positiveClosureAlphabet B) :=
  (hB.addSubmonoid_closure hpos).mono Set.diff_subset

variable {Context : Type v} {c d e : OrdinaryChart Context}

namespace PositiveChartIncrements

end PositiveChartIncrements

namespace OrdinaryChartMap

end OrdinaryChartMap
end Hilbert16.Retest
