import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels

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
