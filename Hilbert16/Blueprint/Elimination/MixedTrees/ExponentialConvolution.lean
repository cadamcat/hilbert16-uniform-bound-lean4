import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `exponentialConvolution`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Entire convolution of a nonempty finite list of exponential kernels,
defined by segment integrals. Repeated costs require no division.
Source: `08-mixed.tex:326–356`. -/
def exponentialConvolution : List ℂ → ℂ → ℂ
  | [], _ => 0
  | [a], L => Complex.exp (-a * L)
  | a :: b :: tail, L => L * ∫ t in (0 : ℝ)..1,
      Complex.exp (-a * (L * (t : ℂ))) *
        exponentialConvolution (b :: tail) (L * (1 - (t : ℂ)))
