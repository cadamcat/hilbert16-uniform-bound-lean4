import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.PlanChartControlled
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.FamilyCoverageOfControls
/-! # Weighted family coverage from common test controls -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The common controls of a weighted plan family are chosen from the chart background identities
before its coverage threshold. Source: `04-calculus.tex:46–70`; `08-mixed.tex:1227–1238`. -/
theorem MixedWeightedChart.familyCoverage_of_controlled
    (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (hcoverage : ChartControlledCoverage (X.jet array) X.nodes_pos X.boxRoom (X.plan array)) :
    ChartFamilyCoverage (X.jet array) X.nodes_pos (X.plan array) :=
  ChartFamilyCoverage.of_controls X.nodes_pos X.boxRoom (X.plan array) hcoverage
    (fun R _ Tf hrooms =>
      (X.plan_chartControlled_of_background array R Tf (fun i => (hrooms i).1)).2)

end Hilbert16.MixedLayers
