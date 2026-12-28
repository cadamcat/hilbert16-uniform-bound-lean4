import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixRoomGrowthHolo
import Hilbert16.AdditiveA.Pending.PrefixRoomGrowthWeighted
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
/-!
# A remaining estimate of the additive prefix data
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Post-lead whole-band room growth (`j > additiveOuterLeadNode hmodel G`) on
planned controlled families (`06-additive.tex:1209–1300`; `07-regular.tex:528–557`). -/
theorem additivePrefix_afterLead_roomGrowth (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (hT : T.Covers
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (hE : ∀ i, ChartReevaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i)) :
    RawRoomGrowthOn T E' (additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word)) :=
  rawRoomGrowthOn_of_cover_local T E'
    (fun sign j α h => by
      by_cases hw : additiveWeightedBand hmodel G j.val
      · exact Or.inr ⟨h, hw⟩
      · exact Or.inl ⟨h, hw⟩)
    (additivePrefix_holomorphicRoomGrowth hmodel X G word R' T seed E' hT hrooms hE)
    (additivePrefix_weightedRoomGrowth hmodel X G word R' T seed E' hT hrooms hE)

end Hilbert16.AdditiveA
