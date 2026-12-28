import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `InfiniteResidualOrder`

One declaration of `Hilbert16.Blueprint.Elimination.InfinitePrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter MeasureTheory
open scoped BigOperators Topology

/-- The slow order pays every rational word power and positive-profile jet
in the entire finite system, including its consecutive subwords.
Source: `06-additive.tex:843–849,914–925,978–994`. -/
def InfiniteResidualOrder {S : SlowProfileList} {p length : ℕ}
    (A : AdditiveSlowSeries S p length) (D J : ℕ) : Prop :=
  ∀ i k, i ≤ k → k ≤ length → ∀ word : List (Fin (S.count + 1 + p)), word.length ≤ D →
    1 + (slowWordDegree A.degree i k : ℝ) + (radialJetWeight S word : ℝ) < (J : ℝ)
