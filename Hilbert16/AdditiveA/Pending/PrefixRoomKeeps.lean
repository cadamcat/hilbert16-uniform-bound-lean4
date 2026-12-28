import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PlanRoom
/-!
# Prefix rooms keep planned rooms
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The prefix room is the ball about the germ (`additivePrefixOrdRoom`), independent of the
request: it contains the room of every later request whose room lies inside a planned room and fits
it there.
Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:73–77`. -/
theorem additivePrefix_room_keeps (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    let pd := additivePrefixData_mk hmodel X G word
    ∀ (R₀ R' : PacketRequest m n k b),
      LaterRequestExtension (additivePrefixPlan hmodel X G word pd R₀).working R' →
      R'.ordinary.larger ⊆ (additivePrefixPlan hmodel X G word pd R₀).working.ordinary.larger →
      OrdinaryRoomFits
        ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G))
        ((additivePrefixPlan hmodel X G word pd R₀).working.withRoom R'.ordinary) R' →
      R'.ordinary.larger ⊆
        pd.room (buildInitialPlan_local
          ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G)) R').working := by
  intro pd R₀ R' hlater hsub hfits z hz
  have hinside := fitPlanRoom_inside
    (buildInitialPlan_local
      ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G)) R₀)
    (additivePlanRoom hmodel X G word (additiveChartData G) pd
      (buildInitialPlan_local
        ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G)) R₀).working)
    (isOpen_additivePlanRoom hmodel X G word (additiveChartData G) pd _)
    (germ_mem_additivePlanRoom hmodel X G word (additiveChartData G) pd _)
    (hsub hz)
  exact hinside.2.2

end Hilbert16.AdditiveA
