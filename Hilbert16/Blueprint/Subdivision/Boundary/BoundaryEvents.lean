import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Subdivision.Boundary.Image
import Hilbert16.Blueprint.Subdivision.Boundary.RegularBoundaryArc
import Hilbert16.Blueprint.Subdivision.Boundary.Tangent
import Hilbert16.Blueprint.Subdivision.Boundary.Transverse
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge

/-!
# `BoundaryEvents`

One declaration of `Hilbert16.Blueprint.Subdivision.Boundary`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- A finite actual frontier partition, with uniform size and fixed signs.
Parameter fibers with no periodic orbit need no event decomposition.
Source: 09-subdivision.tex:657–744. -/
structure BoundaryEvents {d a : ℕ} (A : PolynomialFieldFamily d a)
    (boundary : Space a → Set Plane) (bound : ℕ) where
  pointCount : Space a → ℕ
  arcCount : Space a → ℕ
  point : ∀ p, Fin (pointCount p) → Plane
  arc : ∀ p, Fin (arcCount p) → RegularBoundaryArc
  bounded : ∀ p, pointCount p + arcCount p ≤ bound
  covers : ∀ p C, IsPeriodicOrbit (A.field p) C → C ⊆ square →
    C ∩ boundary p ⊆ (Set.range (point p) ∪ ⋃ j, (arc p j).image)
  subset : ∀ p j, (arc p j).image ⊆ boundary p
  classification : ∀ p j, (arc p j).Transverse (A.field p) ∨
    (arc p j).Tangent (A.field p) ∨ ∀ z ∈ (arc p j).image, (A.field p).toFun z = 0
