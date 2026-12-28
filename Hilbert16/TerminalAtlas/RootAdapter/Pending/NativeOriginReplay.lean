import Hilbert16.AdditiveA.ChargeData
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Tools.PassivePrimitiveReplay
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Convolution
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.WeightedCompatible
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.Pending.ChartDispersalPrimitiveIdentificationTrace
import Hilbert16.TerminalAtlas.RootAdapter.Pending.IdentifiedReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplayOfOrigin
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ReadyRecipeNatives
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptReplayBounds
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptReplayIdentification
/-! # The finite-plan replays of a concrete dispersal

Each origin selects the native construction used at the projected
arguments. Identification retains the same array and finite estimates,
including the good windows of a weighted construction.
Source: `04-calculus.tex:95–127,1107–1137`, `10-terminal.tex:1031–1043`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.MixedLayers Hilbert16.RawPackets Hilbert16.LocalElimination

variable {a m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {K₀ K₁ : ScalarKernel a} {model₀ : PrimitiveCertificate K₀} {model₁ : PrimitiveCertificate K₁}

/-- Read the native replay of the original jet under its agreement with
an identified jet. -/
theorem NativeDispersalReplay.identified {A₀ : PrimitiveFlagMap model₀ C} {word₀ : List (Fin a)}
    (native : NativeDispersalReplay A₀ word₀) (A₁ : PrimitiveFlagMap model₁ C) (word₁ : List (Fin a))
    (agreement : PrimitiveJetAgreement A₀ word₀ A₁ word₁) : NativeDispersalReplay A₁ word₁ := by
  intro P B S free eligible D maps scales sub strict references replay arguments
  obtain ⟨prior, priorArguments, _⟩ := replay_primitive_map A₀ maps scales sub strict references
  obtain ⟨array, E, X, rooms, seams, raw, evidence⟩ := native eligible maps scales sub strict references prior priorArguments
  have projected : PrimitiveJetAgreement prior word₀ replay word₁ := by
    intro x hx
    rw [arguments, priorArguments]
    exact agreement _ (maps hx)
  have same : (X.reidentifyPrimitive replay word₁ projected).freeDomain = X.freeDomain :=
    (X.reidentifyPrimitiveData replay word₁ projected).freeDomain
  refine ⟨array, E, X.reidentifyPrimitive replay word₁ projected,
    ⟨.primitiveIdentification X rooms.origin replay word₁ projected, ?_, ?_,
      X.reidentifyPrimitive_cohortPlanTrace replay word₁ projected rooms.trace⟩,
    seams.reidentify replay word₁ projected, raw.reidentify replay word₁ projected,
    evidence.reidentify rooms.trace replay word₁ projected⟩
  · rw [same]
    exact rooms.forward
  · rw [same]
    exact rooms.slice

/-- The selected concrete origin pays the whole native replay before
its array is identified with the carried table. -/
theorem nativeDispersalReplay_of_origin {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b} {E : FlagChartExtension C}
    {X : ChartDispersal A word array E} (origin : ConcreteChartDispersalOrigin X) : NativeDispersalReplay A word := by
  induction origin with
  | layer X cert fit A word => exact NativeDispersalReplay.layer X fit
  | stable X cert fit A word => exact NativeDispersalReplay.stable X fit
  | weighted X fit _ => exact NativeDispersalReplay.weighted fit
  | @charge _ _ _ G _ word A X fit => exact NativeDispersalReplay.mixedCharge G mixedClusterCalculus fit X.order_eq
  | additive additive X A word => exact NativeDispersalReplay.additive additive X
  | primitiveIdentification _ _ A₁ word₁ agreement prior => exact NativeDispersalReplay.identified prior A₁ word₁ agreement

#print axioms NativeDispersalReplay.identified
#print axioms nativeDispersalReplay_of_origin

end Hilbert16.CleanRoom.Refinement
