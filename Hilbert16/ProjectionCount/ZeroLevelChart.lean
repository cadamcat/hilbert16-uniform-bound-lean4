import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.LocalInverse
/-!
# Smooth charts for regular equation levels

A regular square equation block gives a smooth local graph over the remaining
coordinates.
-/

namespace Hilbert16.ProjectionCount

open scoped ContDiff Topology
open Hilbert16.Blueprint

/-- The parameter coordinates of a point in a product coordinate space. -/
def parameterCoordinates {r n : ℕ} (z : Space (r + n)) : Space r :=
  fun i => z (Fin.castAdd n i)

/-- Add the parameter coordinates to a square equation map. -/
def augmentedEquationMap {r n : ℕ} (F : Space (r + n) → Space n)
    (z : Space (r + n)) : Space r × Space n :=
  (parameterCoordinates z, F z)

end Hilbert16.ProjectionCount
