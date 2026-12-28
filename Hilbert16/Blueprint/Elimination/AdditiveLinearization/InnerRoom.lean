import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveLateralGeometry.innerRoom`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLinearization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The inner clock is an independent complex argument, with modulus
comparable to the frozen inner representative. -/
def AdditiveLateralGeometry.innerRoom (G : AdditiveLateralGeometry)
    (upper : Bool) (q R : ℝ) : Set ℂ :=
  {z | z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧
    q / 2 < ‖z‖ ∧ ‖z‖ < 2 * q}
