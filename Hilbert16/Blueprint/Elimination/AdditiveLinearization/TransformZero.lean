import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveALateralLinearization.transform_zero`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLinearization`, in its own module.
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

/-- The actual graph is the zero fiber of the convergent coordinate change. -/
theorem AdditiveALateralLinearization.transform_zero {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) (upper : Bool) (q R : ℝ)
    (x : AdditiveLateralPoint S) (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R) :
    L.transform upper q R x 0 = L.graph upper q R x := by
  have h := L.taylor_coefficient upper q R x 0 hq hR hx
  simpa only [Function.iterate_zero_apply, Nat.factorial_zero, Nat.cast_one, div_one,
    L.zero_coefficient] using h.symm
