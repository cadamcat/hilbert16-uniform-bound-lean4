import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `removeWidth`

One declaration of `Hilbert16.Blueprint.Elimination.DerivativeCenter`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

def removeWidth {n k : ℕ} (x : Space ((n + 1) + k)) : Space (n + k) :=
  Fin.append (Fin.init (sourceBlock (n := n + 1) (p := k) x))
    (unknownBlock (n := n + 1) (p := k) x)
