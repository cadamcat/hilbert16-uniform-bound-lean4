import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Challenge

/-!
# `planarDeterminant`

One declaration of `Hilbert16.Blueprint.Subdivision.Boundary`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

def planarDeterminant (v w : Plane) : ℝ := v.1 * w.2 - v.2 * w.1
