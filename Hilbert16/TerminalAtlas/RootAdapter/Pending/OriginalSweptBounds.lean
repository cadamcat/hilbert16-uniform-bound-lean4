import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixValues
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
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AdditiveChartLeaf
import Hilbert16.CleanRoom.Calculus.LayerChartLeaf
import Hilbert16.CleanRoom.Calculus.LayerChartTraceBounds
import Hilbert16.CleanRoom.Calculus.MixedChargeChartLeaf
import Hilbert16.CleanRoom.Calculus.StableChartLeaf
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
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.RawPackets.CanonicalAdditiveDispersal
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.Pending.ChartDispersalPrimitiveIdentificationTrace
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.LayerReplayLeaf
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveTraceRecord
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptReplayBounds
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptReplayIdentification
/-! # Finite list replies of the original primitive constructions

Each native chart supplies its own finite requests and good columns
on the selected smaller chart. A real-function identification keeps
those replies on the same core data. Source: `04-calculus.tex:95–127,
223–241`, `08-mixed.tex:1285–1297,1510–1528`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.MixedLayers
open Hilbert16.RawPackets Hilbert16.AdditiveA Hilbert16.CleanRoom.JointGrowth

variable {a m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {K : ScalarKernel a} {model : PrimitiveCertificate K} {A : PrimitiveFlagMap model D}
  {word : List (Fin a)} {array : PairedArray m n b} {E : FlagChartExtension D}
  {X : ChartDispersal A word array E}

/-- The original concrete chart keeps the bounds and sweeps of the
actual restricted packet. -/
theorem _root_.Hilbert16.RawPackets.ConcreteChartDispersalOrigin.sweptBounds
    (origin : ConcreteChartDispersalOrigin X) :
    ChartFramedWithCohortPlanTrace X ∧ SweptReplayBounds X := by
  induction origin with
  | @layer K S R N B Φ X C fit A word =>
    exact ⟨layer_chartFramed_with_cohortPlanTrace X C fit A word,
      .of_ready (layerDispersal_leaf X C fit A word _) (layerCore_zeroPrefixPruned X C fit A word)⟩
  | @stable K S N B Φ X C fit A word =>
    let Y := stableChartDispersal X C fit A word (stable_chartColumnStructure X C fit A word)
    exact ⟨stable_chartFramed_with_cohortPlanTrace X C fit A word, .of_ready
      (stable_dispersalLeaf X C fit A word)
      (zeroPrefixPruned_of_supportPacketTree Y.core (stableExponentMonoid_prefixLeftFinite A) rfl)⟩
  | weighted X compatible sweeps =>
    exact ⟨weighted_chartFramed_with_cohortPlanTrace X, .of_weighted X sweeps⟩
  | @charge K S C G c₀ word A X fit =>
    let Y := X.dispersal X.array rfl
    exact ⟨charge_chartFramed_with_cohortPlanTrace X, .of_ready
      (charge_dispersalLeaf X X.array rfl) (zeroPrefixPruned_of_supportPacketTree Y.core X.monoid_finite rfl)⟩
  | additive additive X A word =>
    let Y := canonicalAdditiveChartDispersal additive X A word
    let pd := additivePrefixData_mk additive X A word
    exact ⟨canonicalAdditive_chartFramed_with_cohortPlanTrace additive X A word, .of_ready
      (canonicalAdditive_dispersalLeaf additive X A word)
      (zeroPrefixPruned_of_supportPacketTree Y.core pd.shifts_prefixLeftFinite rfl)⟩
  | primitiveIdentification X origin A' word' agreement ih =>
    exact ⟨X.reidentifyPrimitive_cohortPlanTrace A' word' agreement ih.1,
      ih.2.reidentify ih.1 A' word' agreement⟩

#print axioms ConcreteChartDispersalOrigin.sweptBounds

end Hilbert16.CleanRoom.Refinement
