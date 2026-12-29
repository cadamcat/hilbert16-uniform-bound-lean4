import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial

/-!
# `mixedCoefficientProduct`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedCoefficientProduct {n : ℕ} (a b : (Fin n → ℕ) → ℂ) (μ : Fin n → ℕ) : ℂ :=
  (finiteFastPolynomial (additiveFastDegree μ) a *
    finiteFastPolynomial (additiveFastDegree μ) b).coeff (Finsupp.equivFunOnFinite.symm μ)
