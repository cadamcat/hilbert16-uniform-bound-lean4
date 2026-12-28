import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.LiftCoherence
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # Finite plans and coherence of the constant chart core -/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
  {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)

/-- Finite truncations on the fixed constant atlas are chosen before any test. -/
def initialChartPlan (R : PacketRequest m n k b) :
    PlannedPacketRequest (initialChartCore C hm E V hV hVsub) R :=
  (buildInitialSourcePlan (initialChartCore C hm E V hV hVsub) R).toPlannedPacketRequest

/-- The planned ordinary arguments stay in the prescribed ordinary ball. -/
theorem initialChartPlan_ordinary (R : PacketRequest m n k b) (t : Space n)
    (ht : complexify t ∈ (initialChartPlan C hm E hV hVsub R).working.ordinary.larger) :
    t ∈ Metric.ball b E.radius :=
  (buildInitialSourcePlan (initialChartCore C hm E V hV hVsub) R).ordinary_source t ht

/-- Equal retained flag determinations give order-zero coherence on every plan. -/
theorem initialChartCore_coherence
    (plan : ∀ R : PacketRequest m n k b,
      PlannedPacketRequest (initialChartCore C hm E V hV hVsub) R) :
    PacketCoherence (initialChartCore C hm E V hV hVsub) 0 plan :=
  packetCoherence_of_injective_lift _ (fun _ _ h => h) plan

end Hilbert16.TerminalAtlas
