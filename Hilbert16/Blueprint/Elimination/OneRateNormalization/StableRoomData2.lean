import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `stableRoomData`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The room data of a stable specification. -/
def stableRoomData (S : StableSpec) : StableRoomData where
  boundRatio := S.field.bound / S.stateRadius
  ordinaryDimension := S.ordinaryDimension
  timeSlack := S.timeSlack
