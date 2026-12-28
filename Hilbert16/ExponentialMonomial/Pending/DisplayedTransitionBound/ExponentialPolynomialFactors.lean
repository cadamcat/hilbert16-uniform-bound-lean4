import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
import Hilbert16.ExponentialMonomial.TaylorPolynomialSeries
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Complete exponential polynomials retain the original atlas factors -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

/-- Full powers and complete exponential polynomials introduce no new factors. -/
theorem TaylorSeries.factorsWithin_exponentialPolynomial {m d : ℕ}
    (D : Finset (Fin m × Space d)) (x : TaylorSeries m d)
    (hx : TaylorSeries.FactorsWithin D x) (N : ℕ) :
    TaylorSeries.FactorsWithin D (TaylorSeries.exponentialPolynomial N x) := by
  have hbasic := TaylorSeries.factorsWithin_basic D
  have hpow : ∀ n, TaylorSeries.FactorsWithin D (TaylorSeries.fullPower x n) := by
    intro n
    induction n with
    | zero => exact hbasic.1
    | succ n ih => exact hbasic.2.2.2.1 _ _ ih hx
  intro p hp f hf
  obtain ⟨n, _, hp⟩ := List.mem_flatMap.mp hp
  exact hbasic.2.2.1 _ _ (hpow n) p hp f hf

end Hilbert16.ExponentialMonomial
