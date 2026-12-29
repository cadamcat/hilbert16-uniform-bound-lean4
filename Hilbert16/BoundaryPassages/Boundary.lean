import Hilbert16.Blueprint.Subdivision.Boundary.Tangent
import Hilbert16.BoundaryPassages.Crossings
import Hilbert16.BoundaryPassages.DefiningOrientation
/-! # Boundary-arc crossings of periodic planar trajectories -/

noncomputable section

namespace Hilbert16.BoundaryPassages

end Hilbert16.BoundaryPassages

namespace Hilbert16.Blueprint.Packages

/-- A transverse boundary arc meets a periodic orbit at most once, and a
connected nonsingular tangent arc meeting that orbit is contained in it. -/
theorem boundary_arc_crossings_proof (V : PolynomialVectorField) (A : RegularBoundaryArc) :
    (A.Transverse V → ∀ C, IsPeriodicOrbit V C → (C ∩ A.image).Subsingleton) ∧
    (A.Tangent V → ∀ C, IsPeriodicOrbit V C →
      (C ∩ A.image).Nonempty → A.image ⊆ C) :=
  Hilbert16.BoundaryPassages.boundary_arc_crossings_of_defining_functions
    Hilbert16.BoundaryPassages.regular_periodic_defining_functions V A

end Hilbert16.Blueprint.Packages
