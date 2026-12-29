import Hilbert16.Retest.ReindexExtraction
/-!
# Taylor extraction across unused exponent levels

An unused-level insertion embeds the old raw/word coefficient fibers and
creates no others. Fibers outside its exponent image are empty. Extension
by zero therefore intertwines the actual normalized ambient Taylor rules
on complete coefficient arrays, including their omitted zero leaves.
-/

noncomputable section

open scoped BigOperators

namespace Hilbert16.Retest

universe u v w

variable {m n : ℕ}

namespace FlagInsertion

/-- Strict-positive old increments remain strict positive after insertion. -/
theorem positive (e : FlagInsertion m n) {g : FlagExponent m} (hg : 0 < g) :
    0 < e.map g := by
  have h : e.addMonoidHom 0 < e.addMonoidHom g := e.orderEmbedding.strictMono hg
  change 0 < e.addMonoidHom g
  simpa only [map_zero] using h

end FlagInsertion

namespace CoefficientArray

variable {R : Type u} {S : Type v}

/-- The actual support of an inserted array is its exact old image. -/
theorem support_refine [AddCommMonoid R] (a : CoefficientArray m R) (e : FlagInsertion m n) :
    Function.support (a.refine e).coeff = e.map '' Function.support a.coeff :=
  e.support_extendCoefficients a.coeff

variable [Ring R] [Ring S]

end CoefficientArray

variable {Context : Type w} {c d : OrdinaryChart Context}

namespace PositiveChartIncrements

/-- Insert the unused exponent coordinates in every actual slot array. -/
def refine (Δ : PositiveChartIncrements m c d) (e : FlagInsertion m n) :
    PositiveChartIncrements n c d where
  value i := (Δ.value i).refine e
  positive := by
    intro i g hg
    have hmem : g ∈ Function.support ((Δ.value i).refine e).coeff := hg
    rw [CoefficientArray.support_refine] at hmem
    obtain ⟨old, hold, rfl⟩ := hmem
    exact e.positive (Δ.positive i old hold)

@[simp]
theorem value_refine (Δ : PositiveChartIncrements m c d) (e : FlagInsertion m n)
    (i : Fin d.dimension) : (Δ.refine e).value i = (Δ.value i).refine e := rfl

end PositiveChartIncrements

namespace OrdinaryChartMap

end OrdinaryChartMap

end Hilbert16.Retest
