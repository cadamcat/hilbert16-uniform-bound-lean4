import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `normalizedCircleIntegral`

One declaration of `Hilbert16.Blueprint.Elimination.MixedConvolution`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- A normalized positively oriented circle integral. The derivative of
the circle supplies `2*π*i*z`, canceling the residue normalization. -/
def normalizedCircleIntegral (radius : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    let z := (radius : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
    z * f z
