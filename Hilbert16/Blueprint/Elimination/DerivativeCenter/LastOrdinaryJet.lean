import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `lastOrdinaryJet`

One declaration of `Hilbert16.Blueprint.Elimination.DerivativeCenter`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- The derivative is always taken in the independent last ordinary slot. -/
def lastOrdinaryJet {n k : ℕ} (order : ℕ) (f : Space ((n + 1) + k) → ℝ) :=
  ambientJet (List.replicate order (Fin.castAdd k (Fin.last n))) f
