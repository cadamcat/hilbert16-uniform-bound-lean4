import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `convolutionMultiplicity`

One declaration of `Hilbert16.Blueprint.Elimination.MixedConvolution`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def convolutionMultiplicity {r : ℕ} (a : Fin (r + 1) → ℂ) (v : ℂ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => a j = v)).card
