import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveBRoomData`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidual`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The room data of a residual additive model. -/
def additiveBRoomData (S : AdditiveBSpec) : AdditiveBRoomData :=
  ⟨S.slow, S.left, S.right, S.leftPower, S.rightPower, S.ordinaryDimension,
    S.field.bound / S.stateRadius⟩
