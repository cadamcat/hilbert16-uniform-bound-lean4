import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `OrderedMixedTree.term`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def OrderedMixedTree.term {S : MixedSpec} (T : OrderedMixedTree S)
    (L W : ℂ) (x : MixedCoefficientPoint S) : ℂ :=
  T.weight x * exponentialConvolution
    (List.ofFn (fun j => ((T.cost j).1 : ℂ) + (W / L) * ((T.cost j).2 : ℂ))) L
