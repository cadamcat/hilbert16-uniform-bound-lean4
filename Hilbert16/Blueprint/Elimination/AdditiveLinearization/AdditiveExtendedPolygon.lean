import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveExtendedPolygon`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLinearization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def additiveExtendedPolygon (factor slope obstacle tilt vertexRadius q R : ℝ)
    (upper : Bool) : Set ℂ :=
  additivePolygon factor slope obstacle tilt q R upper ∪
    Metric.ball (-(factor * R : ℝ) : ℂ) vertexRadius ∪
    Metric.ball ((factor * R : ℝ) : ℂ) vertexRadius
