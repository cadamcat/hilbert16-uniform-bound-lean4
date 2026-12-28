import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `selectedJetWord`

One declaration of `Hilbert16.Blueprint.Elimination.InfinitePrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter MeasureTheory
open scoped BigOperators Topology

/-- Select the ordered derivative positions in one Leibniz factor. Summing
over all subsets retains the exact multiplicities of repeated slots. -/
def selectedJetWord {n : ℕ} (word : List (Fin n)) (s : Finset (Fin word.length)) :
    List (Fin n) :=
  ((List.finRange word.length).filter (fun i => i ∈ s)).map (fun i => word.get i)
