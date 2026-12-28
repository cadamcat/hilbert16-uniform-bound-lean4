import Hilbert16.Blueprint.Subdivision.Boundary.PlanarDeterminant
import Hilbert16.Blueprint.Subdivision.Boundary.RegularBoundaryArc
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Challenge

/-!
# `RegularBoundaryArc.Transverse`

One declaration of `Hilbert16.Blueprint.Subdivision.Boundary`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

def RegularBoundaryArc.Transverse (A : RegularBoundaryArc) (V : PolynomialVectorField) : Prop :=
  (∀ t ∈ A.interval, 0 < planarDeterminant (V.toFun (A.curve t)) (deriv A.curve t)) ∨
    (∀ t ∈ A.interval, planarDeterminant (V.toFun (A.curve t)) (deriv A.curve t) < 0)
