import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputFamily
/-! # Rooms on retained initial chart paths -/

noncomputable section

namespace Hilbert16.LocalElimination

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
open Hilbert16.OneRateLayers.PathSupply Hilbert16.TerminalAtlas.InitialChartData

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- At the initial chart the requested response is available throughout
the chart rooms. A history still carries its own chart-path context.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,108–133,663–673`. -/
def initialChartRetainedData (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) :
    PacketData (initialChartCore C hm E C.freeDomain C.free_open subset_rfl) :=
  initialChartRoomData C hm E

end Hilbert16.LocalElimination
