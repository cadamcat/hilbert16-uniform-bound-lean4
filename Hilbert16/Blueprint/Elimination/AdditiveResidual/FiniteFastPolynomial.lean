import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `finiteFastPolynomial`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidual`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- A finite total-degree polynomial in independent fast/state increments.
No convergence of an unrestricted mixed series is used in its formation. -/
def finiteFastPolynomial {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
      (c (fun i => (μ i).val))
