import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `ordinaryAffineMap`

One declaration of `Hilbert16.Blueprint.Elimination.DerivativeCenter`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

def ordinaryAffineMap {n k : ℕ} (b : Space (n + 1))
    (L : Space (n + 1) ≃L[ℝ] Space (n + 1)) (x : Space ((n + 1) + k)) :
    Space ((n + 1) + k) :=
  Fin.append (b + L (sourceBlock (n := n + 1) (p := k) x))
    (unknownBlock (n := n + 1) (p := k) x)
