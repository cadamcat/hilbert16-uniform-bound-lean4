import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedCoefficientAnalytic`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Finite analytic operation at the actual constant coefficient. -/
def mixedCoefficientAnalytic {n : ℕ} (f : ℂ → ℂ) (a : (Fin n → ℕ) → ℂ)
    (μ : Fin n → ℕ) : ℂ :=
  let N := additiveFastDegree μ
  let P := finiteFastPolynomial N a - MvPolynomial.C (a 0)
  (∑ j ∈ Finset.range (N + 1),
    MvPolynomial.C (iteratedDeriv j f (a 0) / (j.factorial : ℂ)) * P ^ j).coeff
      (Finsupp.equivFunOnFinite.symm μ)
