import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveAWorkingPoint`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- An actual padded lateral interior, retaining the original parameter
domain. No new boundary data are prescribed on this restriction. -/
def additiveAWorkingPoint {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (profileRadius parameterRadius : ℝ) (upper : Bool) (q R : ℝ)
    (x : AdditiveLateralPoint S) : Prop :=
  x ∈ additiveAParameterDomain L.geometry S profileRadius parameterRadius upper q R ∧
    x.2.1 ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt q R upper ∧
    Metric.ball x.2.1 (L.geometry.padding / 2 * ‖x.2.1‖) ⊆
      additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q R upper
