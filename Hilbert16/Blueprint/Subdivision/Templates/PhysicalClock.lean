import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Challenge
import Hilbert16.Graphs.FiniteJetGraphs

/-!
# `physicalClock`

One declaration of `Hilbert16.Blueprint.Subdivision.Templates`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

def physicalClock (horizontal : Bool) (z : Plane) : ℝ := if horizontal then z.1 else z.2
