import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeDispersal
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.DispersalPieces
import Hilbert16.AdditiveA.Pending.ChargePlanBackground
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.RawPackets.ChartCohortResponses
import Hilbert16.RawPackets.CoveredFamilyChartResponse
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OneRateLayers
open Set Filter Hilbert16.RawPackets Hilbert16.Blueprint Hilbert16.AdditiveA

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The chosen additive prefix and plan supply a response from a common
context and cohort coverage threshold on the supplied family.
Source: `06-additive.tex:1209–1748`; `03-separation.tex:91–112`. -/
theorem additive_cohortPlannedResponses (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    let Y := additiveChartDispersal hmodel X G word
    ChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound := by
  let pieces := exists_additiveDispersalPieces hmodel X G word
  let pd := pieces.choose
  let growthBound := pieces.choose_spec.choose
  let hpieces := pieces.choose_spec.choose_spec
  let hpd := hpieces.2.2.2.2.1
  change ChartCohortPlannedResponses (additivePrefixJet hmodel X G word pd)
    (additiveMap_nodes_pos hmodel G) (additivePrefixPlan hmodel X G word pd) growthBound
  intro β member
  exact chartResponse_of_covered_family _ _ member _ growthBound
    0 (fun _ => Nat.zero_le _) 0 (fun _ => (PacketRequest.minimumSideWeight_positive _).le)
    (additiveRequestPlan_chart hmodel X G word (additiveChartData G) pd)
    (additivePrefixPlan_background_bounded hmodel X G word pd)
    (fun R' _ T hT hrooms seed E' hE window =>
      (additivePrefix_plannedRawBounds hmodel X G word pd hpd R' T seed E' hT hrooms hE window).imp
        fun _ h => h.1)
    (hpieces.2.2.1.growthFrom 0) hpd.cutoff_domain hpd.cutoff_tag hpd.cutoff_value
    hpd.raw_domain_retag (additivePrefixPlan_backgroundCutoff_pos hmodel X G word pd)

end Hilbert16.OneRateLayers
