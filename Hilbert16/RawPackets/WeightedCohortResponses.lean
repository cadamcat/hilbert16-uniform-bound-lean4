import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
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
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.MixedLayers.Weighted.Pending.RawDomainRetag
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.RawPackets.ChartCohortResponses
import Hilbert16.RawPackets.CoveredFamilyChartResponse
set_option autoImplicit false
noncomputable section
namespace Hilbert16.MixedLayers
open Set Filter Hilbert16.RawPackets Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A) (array : PairedArray m n b)


/-- The actual chart dispersal supplies a response after context and cohort
coverage have been joined on the supplied family.
Source: `08-mixed.tex:438–517,1138–1423`; `03-separation.tex:91–112`. -/
theorem cohortPlannedResponses (harray : array = X.array) :
    let Y := X.dispersal array harray
    ChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound := by
  dsimp only
  intro β member
  exact chartResponse_of_covered_family (X.jet array) X.nodes_pos member (X.plan array) _ 2 (X.plan_jetOrder array)
    (2 + X.extraWeight) (X.extra_sideWeight array)
    (X.plan_chart array) (X.background_bounded array)
    (fun R' _ T hT hrooms seed E' hE window => X.plannedRawBounds array harray R' T hT hrooms seed E' hE window)
    (X.exists_familyGrowth array).choose_spec.shapeRep
    (fun _ _ => rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)
    (X.raw_domain_retag array)
    (fun R' l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)

end MixedWeightedChart
end Hilbert16.MixedLayers
