import Hilbert16.Blueprint.Subdivision.Boundary.Image
import Hilbert16.Blueprint.Subdivision.Boundary.RegularBoundaryArc
import Hilbert16.Blueprint.Subdivision.Boundary.Tangent
import Hilbert16.Blueprint.Subdivision.Boundary.Transverse
import Hilbert16.BoundaryPassages.Crossings
import Hilbert16.BoundaryPassages.DefiningOrientation
import Hilbert16.BoundaryPassages.OrientedSides
import Hilbert16.Challenge
/-! # Boundary-arc crossings of periodic planar trajectories -/

noncomputable section

namespace Hilbert16.BoundaryPassages

/-- Uniformly oriented transverse crossings of a regular Jordan curve occur at most once. -/
theorem oriented_simple_periodic_crossings : OrientedSimplePeriodicCrossings :=
  oriented_simple_periodic_crossings_of_defining_functions regular_periodic_defining_functions

#print axioms oriented_simple_periodic_crossings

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

#print axioms boundary_arc_crossings_proof

end Hilbert16.Blueprint.Packages
