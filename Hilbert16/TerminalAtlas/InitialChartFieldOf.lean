import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAtlas.InitialChartDataOf
import Hilbert16.TerminalAtlas.InitialChartField
/-! # The initial field on its literal data object -/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

/-- The initial field uses the same literal data object. -/
def initialChartFieldOf {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)
    (htail : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) :
    InitialChartField C E V :=
  InitialChartField.ofData C hm E hV hVsub htail
    (initialChartDataOf C hm E hV hVsub htail)

end Hilbert16.TerminalAtlas
