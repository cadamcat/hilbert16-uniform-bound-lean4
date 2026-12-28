import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveARoomData`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLinearization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The room data of a damped additive model. -/
def additiveARoomData (S : AdditiveASpec) : AdditiveARoomData :=
  ⟨S.slow, S.ordinaryDimension, S.sign, S.field.bound / S.stateRadius⟩
