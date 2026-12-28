import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedRoomData`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The room data of a mixed specification. -/
def mixedRoomData (S : MixedSpec) : MixedRoomData where
  damped := S.damped
  left := S.left
  right := S.right
  ordinaryDimension := S.ordinaryDimension
  fieldBound := S.field.bound
  slopeLimit := S.slopeLimit
  fastLower := S.fastLower
  stateRadius := S.stateRadius
  parameterRadius := S.parameterRadius
  profileRadius := S.profileRadius
