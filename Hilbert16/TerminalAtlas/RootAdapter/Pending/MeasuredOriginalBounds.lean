import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AdditiveChartLeaf
import Hilbert16.CleanRoom.Calculus.LayerChartTraceBounds
import Hilbert16.CleanRoom.Calculus.MixedChargeChartLeaf
import Hilbert16.CleanRoom.Calculus.ScheduledAdditivePlans
import Hilbert16.CleanRoom.Calculus.ScheduledChargePlans
import Hilbert16.CleanRoom.Calculus.ScheduledLayerStablePlans
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOwnExtension
import Hilbert16.CleanRoom.Calculus.StableChartLeaf
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.WeightedCurves.SweptOwnPlans
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Dispersal
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.MixedLayers.WeightedCompatible
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.RawPackets.CanonicalAdditiveDispersal
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredReplayBounds
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredWeightedOwnPlans
import Hilbert16.TerminalAtlas.RootAdapter.Pending.OriginalSweptBounds
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptReplayBounds
/-! # The finite source classes of the actual original calls -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.MixedLayers
open Hilbert16.RawPackets Hilbert16.AdditiveA Hilbert16.CleanRoom.JointGrowth

variable {a m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {K : ScalarKernel a} {model : PrimitiveCertificate K} {A : PrimitiveFlagMap model D}
  {word : List (Fin a)} {array : PairedArray m n b} {E : FlagChartExtension D}
  {X : ChartDispersal A word array E}

/-- The selected original primitive, also after identification by an
equal real jet, has its actual sweeps and the source floor at the finite
labels and word lengths on each smaller chart of its plan trace.
Source: `04-calculus.tex:34–77,95–127,223–241`; `08-mixed.tex:1428–1437`. -/
theorem _root_.Hilbert16.RawPackets.ConcreteChartDispersalOrigin.measuredReplayBounds
    (origin : ConcreteChartDispersalOrigin X) : MeasuredReplayBounds X := by
  induction origin with
  | @layer K S R N B Φ X C fit A word =>
    exact MeasuredReplayBounds.of_ready (layerDispersal_leaf X C fit A word _) (layer_measuredReadyPlans X C fit A word)
  | @stable K S N B Φ X C fit A word =>
    exact MeasuredReplayBounds.of_ready (stable_dispersalLeaf X C fit A word) (stable_measuredReadyPlans X C fit A word)
  | weighted X compatible sweeps =>
    intro E' V Q trace C chart Z same
    exact ⟨_, Q.growthBound_sameShape, measuredWeightedOwnPlans chart Z same trace sweeps⟩
  | @charge K S C G c₀ word A X fit =>
    exact MeasuredReplayBounds.of_ready (charge_dispersalLeaf X X.array rfl) (charge_measuredReadyPlans X X.array rfl)
  | additive additive X A word =>
    exact MeasuredReplayBounds.of_ready (canonicalAdditive_dispersalLeaf additive X A word)
      (additive_measuredReadyPlans additive X A word)
  | primitiveIdentification X origin A' word' agreement ih =>
    exact ih.reidentify origin.sweptBounds.1 A' word' agreement

#print axioms ConcreteChartDispersalOrigin.measuredReplayBounds

end Hilbert16.CleanRoom.Refinement
