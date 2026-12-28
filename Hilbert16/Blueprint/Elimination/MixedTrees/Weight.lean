import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `OrderedMixedTree.weight`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Actual field derivatives, amplitude monomials and homogeneous input
leaves. No numerical clock enters this coefficient function. -/
def OrderedMixedTree.weight {S : MixedSpec} (T : OrderedMixedTree S)
    (x : MixedCoefficientPoint S) : ℂ :=
  x.2.2.1 ^ T.inputCount * ∏ parent,
    mixedEventCoefficient S (T.index parent) (T.children parent).length x *
      fastMonomial (Fin.append x.1 x.2.1) (T.index parent)
