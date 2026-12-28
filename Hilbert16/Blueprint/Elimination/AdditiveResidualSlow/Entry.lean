import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveBResidualTransformation.entry`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidualSlow`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The ordinary state derivative is taken before any graph substitution. -/
def AdditiveBResidualTransformation.entry {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (e : AdditiveBSlowEntry S)
    (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S) : ℂ :=
  iteratedDeriv e.stateOrder (fun u => if e.transform then
    T.transformCoefficient upper q R e.index (x.1, u) else
    T.driftCoefficient upper q R e.index (x.1, u)) x.2
