import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `lastOrdinary`

One declaration of `Hilbert16.Blueprint.Elimination.DerivativeCenter`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

def lastOrdinary {n k : ℕ} (x : Space ((n + 1) + k)) : ℝ :=
  x (Fin.castAdd k (Fin.last n))
