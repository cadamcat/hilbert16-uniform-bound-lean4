import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalPlanRoom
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
/-! # Test inputs in the plan room -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The ordinary parts of the test inputs of the rooms lie in the plan room of the initial working request. -/
theorem additive_testInput_mem_planRoom (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ ((T.test i).geometry.room sign j).domain) :
    complexOrdinaryPart ((T.test i).input z) ∈ additivePlanRoom hmodel X G word (additiveChartData G)
      (additivePrefixData_mk hmodel X G word)
      (buildInitialPlan_local ((additivePrefixJet hmodel X G word
        (additivePrefixData_mk hmodel X G word)).toCore (additiveMap_nodes_pos hmodel G)) R').working := by
  have hord : complexOrdinaryPart ((T.test i).input z) = (T.test i).ordinary.value z := by
    funext t
    simp [PacketTest.input, complexOrdinaryPart, Fin.append]
  rw [hord]
  exact fitPlanRoom_inside _ _ _ _ ((T.test i).room_ordinary_range hz).2


end Hilbert16.AdditiveA
