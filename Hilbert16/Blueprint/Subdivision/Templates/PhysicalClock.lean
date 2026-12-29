import Hilbert16.Blueprint.Subdivision.LiteralCharts

/-!
# `physicalClock`

One declaration of `Hilbert16.Blueprint.Subdivision.Templates`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

def physicalClock (horizontal : Bool) (z : Plane) : ℝ := if horizontal then z.1 else z.2
