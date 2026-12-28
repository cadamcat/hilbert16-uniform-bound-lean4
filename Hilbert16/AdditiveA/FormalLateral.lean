import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Formal coefficients along the actual lateral paths

The formal coefficient family of the graph, fiber and slope entries, and the
padded lateral regions on which actual entries are compared with the formal
truncations: an independent inner clock, amplitudes in a fixed fraction of the
lateral profile box, and a disk around the lateral variable, of radius
proportional to its modulus, inside the polygon.
Source: `06-additive.tex:416–473,562–694`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The formal coefficients of the three kinds of entries: the formal graph,
the fiber Taylor coefficients of the formal fiber change, and the formal state
slope. -/
def formalCoeffs (S : AdditiveASpec) : AdditiveASlowEntry → ℕ → FormalPoint S → ℂ
  | .graph => formalGraph S
  | .fiber m _ => fun j Y => iteratedDeriv m (formalTransform S j Y) 0 / (m.factorial : ℂ)
  | .slope => formalSlope S

/-- Padded lateral points: inner clock in the inner room, amplitudes in the
`ε`-fraction of the lateral profile box, and the disk of radius `p |w|` about
the lateral variable `w` inside the polygon. -/
def lateralCore {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (ε p : ℝ)
    (upper : Bool) (q R : ℝ) : Set (AdditiveLateralPoint S) :=
  {x | x.1 ∈ L.geometry.innerRoom upper q R ∧
    x.2.1 ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt q R upper ∧
    Metric.ball x.2.1 (p * ‖x.2.1‖) ⊆ additivePolygon L.geometry.factor L.geometry.slope
      L.geometry.obstacle L.geometry.tilt q R upper ∧
    x.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter) (ε * L.profileRadius)
      (ε * L.parameterRadius) R}

end Hilbert16.AdditiveA
