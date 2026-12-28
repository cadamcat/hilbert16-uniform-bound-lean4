import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteSlowJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteWordJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.SelectedJetWord
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `infiniteWordDerivative`

One declaration of `Hilbert16.Blueprint.Elimination.InfinitePrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter MeasureTheory
open scoped BigOperators Topology

/-- The exact differentiated triangular equation in radial time. -/
def infiniteWordDerivative {S : SlowProfileList} {p length : ℕ}
    (A : AdditiveSlowSeries S p length) (c : InfiniteSlowJets S p length)
    (U : InfiniteWordJets S p) (e : Fin length) (k : ℕ)
    (word : List (Fin (S.count + 1 + p))) (q w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  radialPower (A.degree e) w / (w : ℂ) *
    ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
      c q e (selectedJetWord word s) w z *
        U (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q w z
