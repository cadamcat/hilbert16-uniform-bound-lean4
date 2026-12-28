import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveBResidualTransformation.transform_constant_zero`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidual`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

/-- The finite Taylor composition really has a transformation with zero
constant fast coefficient. -/
theorem AdditiveBResidualTransformation.transform_constant_zero {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S) :
    T.transformCoefficient upper q R 0 x = 0 := by
  apply T.transform_balanced
  simp [additiveImbalance, additiveLeftCharge, additiveRightCharge]
