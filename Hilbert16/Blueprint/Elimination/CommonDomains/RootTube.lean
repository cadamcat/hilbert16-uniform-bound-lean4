import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `rootTube`

One declaration of `Hilbert16.Blueprint.Elimination.CommonDomains`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- A closed unknown tube over an open source ball. All unknown slots remain
independent when field derivatives are estimated. -/
def rootTube {n p : ℕ} (anchor : Space n) (root : Space n → Space p)
    (sourceRadius unknownRadius : ℝ) : Set (Space (n + p)) :=
  {z | sourceBlock z ∈ Metric.ball anchor sourceRadius ∧
    ‖unknownBlock z - root (sourceBlock z)‖ ≤ unknownRadius}
