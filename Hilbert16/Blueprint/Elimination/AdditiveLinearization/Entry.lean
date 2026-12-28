import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveALateralLinearization.entry`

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

/-- Actual entry functions retained for subsequent formal/Gevrey extraction.
In the slope entry the original field is differentiated before the graph
value is inserted. -/
def AdditiveALateralLinearization.entry {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) (e : AdditiveASlowEntry)
    (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) : ℂ :=
  match e with
  | .graph => L.graph upper q R x
  | .fiber m _ => L.coefficient upper q R x m
  | .slope => additiveAStateSlope L.geometry S upper q R x (L.graph upper q R x)
