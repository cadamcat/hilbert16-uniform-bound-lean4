import Hilbert16.Blueprint.Subdivision.Boundary.RegularBoundaryArc

/-!
# `RegularBoundaryArc.image`

One declaration of `Hilbert16.Blueprint.Subdivision.Boundary`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

def RegularBoundaryArc.image (A : RegularBoundaryArc) : Set Plane := A.curve '' A.interval
