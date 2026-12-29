import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter

/-!
# `additiveBSlowWorkingPoint`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidualSlow`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def additiveBSlowWorkingPoint {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (profileRadius ordinaryRadius : ℝ) (upper : Bool) (q R : ℝ)
    (qArg w : ℂ) (z : AdditiveBSlowArguments S) : Prop :=
  additiveBSlowPoint S qArg w z ∈ additiveBParameterDomain T.geometry S
    T.profileRadius T.parameterRadius T.stateRadius upper q R ∧
  z ∈ radialProfileBox S.slow (additiveBSlowCenter S) profileRadius ordinaryRadius R ∧
  Metric.ball w (T.geometry.padding / 2 * ‖w‖) ⊆
    additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle T.geometry.tilt q R upper
