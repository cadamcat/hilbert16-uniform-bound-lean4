import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.OneRateLayers.Pending.LiftCoherence
/-! # Finite plans and coherence of the constant chart core -/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
  {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)

/-- Equal retained flag determinations give order-zero coherence on every plan. -/
theorem initialChartCore_coherence
    (plan : ∀ R : PacketRequest m n k b,
      PlannedPacketRequest (initialChartCore C hm E V hV hVsub) R) :
    PacketCoherence (initialChartCore C hm E V hV hVsub) 0 plan :=
  packetCoherence_of_injective_lift _ (fun _ _ h => h) plan

end Hilbert16.TerminalAtlas
