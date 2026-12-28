import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
/-! # Ordinary room fit through finite constant-atlas preparation -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
  {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)

/-- The constant atlas has entire terminal coefficients and no extra item
neighborhoods. Preparation keeps the requested ordinary domain requirements,
so a room that fits the request also fits its finite preparation. -/
theorem fittedPlan_fits (O R : PacketRequest m n k b)
    (hfit : OrdinaryRoomFits (initialChartCore C hm E V hV hVsub) O R) :
    OrdinaryRoomFits (initialChartCore C hm E V hV hVsub) O
      (initialChartFittedPlan C E hm hV hVsub R).working := by
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    exact subset_univ _
  · intro U hU hnot
    exact hfit.2.1 U hU hnot
  · intro U hU
    rcases hU with ⟨t, _, _, ht⟩ | ⟨x, _, _, hx⟩ | ⟨u, _, _, hu⟩
    · change U ∈ ([] : List (Set (ComplexSpace n))) at ht
      simp only [List.not_mem_nil] at ht
    · change U ∈ ([] : List (Set (ComplexSpace n))) at hx
      simp only [List.not_mem_nil] at hx
    · change U ∈ ([] : List (Set (ComplexSpace n))) at hu
      simp only [List.not_mem_nil] at hu

end Hilbert16.TerminalAtlas.InitialChartData
