import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveLateralGeometry.domain`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLinearization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def AdditiveLateralGeometry.domain (G : AdditiveLateralGeometry)
    (upper : Bool) (q R : ℝ) : Set ℂ :=
  additiveExtendedPolygon G.factor G.slope G.obstacle G.tilt G.vertexRadius q R upper
