import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
/-! # Continuation of selected tests on the same chart path -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- Fitting the ordinary room preserves every join of the request. -/
theorem fittedPlan_joins (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (R : PacketRequest m n k b) :
    (initialChartFittedPlan C E hm hV hVsub R).working.retainedJoins = R.retainedJoins := rfl

/-- Chart fitting changes no numerical join permission or normalization,
so later requests remain later after finite source preparation. -/
theorem fittedPlan_later (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) {O R : PacketRequest m n k b}
    (hr : LaterRequestExtension O R) :
    LaterRequestExtension O (initialChartFittedPlan C E hm hV hVsub R).working := by
  rcases hr with ⟨hf, he, hb, hs, hw, hn⟩
  exact ⟨hf.trans (initialChartFittedPlan C E hm hV hVsub R).refines,
    he, hb, hs, hw, hn⟩

end Hilbert16.TerminalAtlas.InitialChartData
