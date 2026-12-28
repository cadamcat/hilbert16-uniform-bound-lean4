import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `OrderedMixedTree`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- A planar tree with its events in chronological order. A `none` child
is a homogeneous input leaf; such leaves occur only in the damped model.
Every nonroot event occurs once as a child of a later event, so the last
event is the root. The field support supplies a fast factor at each event.
Source: `08-mixed.tex:306–325,363–382`. -/
structure OrderedMixedTree (S : MixedSpec) where
  eventCount : ℕ
  event_positive : 0 < eventCount
  index : Fin eventCount → MixedFastIndex S
  children : Fin eventCount → List (Option (Fin eventCount))
  chronological : ∀ parent child, some child ∈ children parent → child < parent
  occurrence : ∀ child, (∑ parent, (children parent).count (some child)) =
    if child.val + 1 < eventCount then 1 else 0
  no_undamped_input : S.damped = false → ∀ parent, none ∉ children parent
  fast_event : ∀ parent,
    (∃ j ∈ S.left.fast, 0 < index parent (Fin.castAdd S.right.count j)) ∨
      ∃ j ∈ S.right.fast, 0 < index parent (Fin.natAdd S.left.count j)
