import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitiveRooms
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization2
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficients
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedConvolutionClusters
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastCompatibleCharts
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients2
import Hilbert16.Blueprint.Pending.AdditiveAExplicitFamily
import Hilbert16.MixedLayers.SeparatedInstance
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralData
import Hilbert16.MixedLayers.FastAdmissibility
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralData
import Hilbert16.MixedLayers.ChartExistence
import Hilbert16.MixedLayers.Weighted.Pending.FastStageClose
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixPoleBall
import Hilbert16.MixedLayers.ComparableInstance
import Hilbert16.MixedLayers.Weighted.Pending.FastNeighbourClose
import Hilbert16.MixedLayers.RetainedMeromorphic
import Hilbert16.MixedLayers.SmallChargeFunctions
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleFamily
import Hilbert16.OneRateLayers.Stable.Pending.StablePassageExists
import Hilbert16.OneRateLayers.Normalization
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleDetuning
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose
import Hilbert16.MixedLayers.SeparatedExistence
import Hilbert16.MixedLayers.Weighted.CostControl
import Hilbert16.MixedLayers.TerminalDescent
import Hilbert16.OneRateLayers.Rectification
import Hilbert16.MixedLayers.Libraries
import Hilbert16.OneRateLayers.StableLibrary
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.ConstructiveStablePackets
import Hilbert16.RawPackets.PrimitiveLibrarySourceRetention
/-! # Source-backed independent kernels for local additive action

Numerical rooms are chosen after the normalized field and before its
independent arguments. The selected one-rate library keeps chart response
sources on its actual packet arrays. Source: 10-terminal.tex:521–555,973–1029;
11-counting.tex:724–778,838–871.
-/

noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli

variable {S : AdditiveBSpec} {reference : ℝ} {χ : Space S.slow.count}
  {η : Space S.ordinaryDimension} {δ M : ℝ}

/-- An actual independent numerical kernel room with its selected source library. -/
structure SegmentKernel (R : SegmentFieldRoom S reference χ η δ M) where
  room : LayerRoom R.spec
  threshold_positive : 0 < room.thr
  library : RetestablePrimitiveLibrary (.layer R.spec (room.certificate threshold_positive))
  sources : PrimitiveLibraryChartCohortSources library

/-- The same numerical kernel, certificate, working room and selected library. -/
def SegmentKernel.primitive {R : SegmentFieldRoom S reference χ η δ M} (Q : SegmentKernel R) :
    AdmittedPrimitive (1 + (S.left.count + (S.right.count + (1 + parameterCount S)))) :=
  Q.room.admitted Q.threshold_positive Q.library

end Hilbert16.RawPackets.AdditiveBActionNormalization
