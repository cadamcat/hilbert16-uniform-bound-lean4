import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `InfiniteWordJets`

One declaration of `Hilbert16.Blueprint.Elimination.InfinitePrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter MeasureTheory
open scoped BigOperators Topology

abbrev InfiniteWordJets (S : SlowProfileList) (p : ℕ) :=
  ℕ → ℕ → List (Fin (S.count + 1 + p)) → ℝ → ℝ →
    ComplexSpace (S.count + 1 + p) → ℂ
