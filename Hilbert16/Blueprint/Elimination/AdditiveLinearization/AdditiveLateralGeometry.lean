import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveLateralGeometry`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLinearization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Actual lateral geometry with room for the two zero-data vertices and
for the positive radial working interval. The constants precede all
coefficient/derivative requests. Source: `06-additive.tex:193–228`. -/
structure AdditiveLateralGeometry where
  threshold : ℝ
  threshold_large : 1 < threshold
  factor : ℝ
  factor_large : 8 < factor
  slope : ℝ
  slope_large : 2 < slope
  tilt : ℝ
  tilt_positive : 0 < tilt
  tilt_small : tilt < 1 / 8
  obstacle : ℝ
  obstacle_positive : 0 < obstacle
  obstacle_small : obstacle < tilt / 4
  vertexRadius : ℝ
  vertexRadius_positive : 0 < vertexRadius
  vertexRadius_small : vertexRadius < 1 / 8
  padding : ℝ
  padding_positive : 0 < padding
  logarithm : Bool → ℝ → ℝ → ℂ → ℂ
  analytic : ∀ upper q R, threshold < q → 4 * q < R →
    AnalyticOnNhd ℂ (logarithm upper q R)
      (additiveExtendedPolygon factor slope obstacle tilt vertexRadius q R upper)
  exponential : ∀ upper q R w, threshold < q → 4 * q < R →
    w ∈ additiveExtendedPolygon factor slope obstacle tilt vertexRadius q R upper →
    Complex.exp (logarithm upper q R w) = w
  derivative : ∀ upper q R w, threshold < q → 4 * q < R →
    w ∈ additiveExtendedPolygon factor slope obstacle tilt vertexRadius q R upper →
    HasDerivAt (logarithm upper q R) w⁻¹ w
  radial_room : ∀ upper q R w, threshold < q → 4 * q < R → w ∈ Icc q R →
    (w : ℂ) ∈ additivePolygon factor slope obstacle tilt q R upper ∧
    Metric.ball (w : ℂ) (padding * |w|) ⊆ additivePolygon factor slope obstacle tilt q R upper
  radial_logarithm : ∀ upper q R w, threshold < q → 4 * q < R → w ∈ Icc q R →
    logarithm upper q R (w : ℂ) = (Real.log w : ℂ)
  left_logarithm : ∀ upper q R, threshold < q → 4 * q < R →
    logarithm upper q R (-(factor * R : ℝ) : ℂ) =
      (Real.log (factor * R) : ℂ) + Complex.I * (if upper then Real.pi else -Real.pi)
