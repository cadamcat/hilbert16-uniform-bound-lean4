import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DispersalChartLeaf
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.MixedLayers.WeightedCompatible
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalAtlas.RootAdapter.Leaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.LayerReadyRecipeReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.LayerRecipeTable
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecordedReplayLeafSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptReplayBounds
import Hilbert16.TerminalAtlas.RootAdapter.Pending.WeightedReplay
/-! # Native replies of the retained primitive occurrences

For each eligible refinement the carried table supplies a replay at
the projected arguments. The trace of that replay carries either ready
bounds or its own short good windows into the common chart selection.
Source: `04-calculus.tex:95–127,1107–1137`, `11-counting.tex:881–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.MixedLayers Hilbert16.RawPackets
open Hilbert16.LocalElimination Hilbert16.TerminalAtlas.RootAdapter Joint

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {input : PrimitiveFlagMap model C} {word : List (Fin a)}

/-- The selected primitive occurrence supplies its replay on the
common projected chart and its native finite-plan evidence. -/
def NativeRecipeReplay (w : PrimitiveOccurrence model input word) : Prop :=
  ∀ {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
    {S : FlagSaturation (packetOrdinaryFlag P.core B)} {free : Fin k ↪o Fin S.freeCount},
    FloorPlan.eligible S free →
    ∀ {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit},
      MapsTo (project S free) D.domain C.domain →
      (∀ x ∈ D.domain, ∀ j, D.scale x (S.oldNode j) = C.scale (project S free x) j) →
      ∀ sub : ℕ → ℕ, StrictMono sub →
      (∀ q, project S free (D.reference q) = C.reference (sub q)) →
      ∀ replay : PrimitiveFlagMap model D, replay.arguments = input.arguments ∘ project S free →
        PrimitiveRooms.slice D free (fun _ => 1) D.freeDomain →
        ∃ (E : FlagChartExtension D)
          (Y : ChartDispersal replay word
            (w.table S.scaleCount S.ordinaryCount S.freeCount S.signature S.flag.ordinaryLimit D replay word) E),
          DispersalRooms free Y ∧ PlanSeams S.oldNode Y ∧ RawSeams S.oldNode Y ∧ SweptReplayBounds Y

/-- The native replay supplies the existing raw identities and its
actual finite-plan evidence at the projected arguments. -/
def NativeDispersalReplay (input : PrimitiveFlagMap model C) (word : List (Fin a)) : Prop :=
  ∀ {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
    {S : FlagSaturation (packetOrdinaryFlag P.core B)} {free : Fin k ↪o Fin S.freeCount},
    FloorPlan.eligible S free →
    ∀ {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit},
      MapsTo (project S free) D.domain C.domain →
      (∀ x ∈ D.domain, ∀ j, D.scale x (S.oldNode j) = C.scale (project S free x) j) →
      ∀ sub : ℕ → ℕ, StrictMono sub →
      (∀ q, project S free (D.reference q) = C.reference (sub q)) →
      ∀ replay : PrimitiveFlagMap model D, replay.arguments = input.arguments ∘ project S free →
        ∃ (array : PairedArray S.scaleCount S.ordinaryCount S.flag.ordinaryLimit) (E : FlagChartExtension D)
          (Y : ChartDispersal replay word array E),
          DispersalRooms free Y ∧ PlanSeams S.oldNode Y ∧ RawSeams S.oldNode Y ∧ SweptReplayBounds Y

/-- Identify the native array with the library table carried by the
original occurrence on the one common free slice. -/
theorem NativeDispersalReplay.atOccurrence (native : NativeDispersalReplay input word)
    (library : RetestablePrimitiveLibrary model) (source : PrimitiveLibraryForwardPlanSources library)
    (w : PrimitiveOccurrence model input word) (same : w.table = table library) : NativeRecipeReplay w := by
  intro P B S free eligible D maps scales sub strict references replay arguments sliced
  obtain ⟨array, E, X, rooms, seams, raw, evidence⟩ :=
    native eligible maps scales sub strict references replay arguments
  obtain ⟨_, _, canonical⟩ :=
    (source S.scaleCount S.ordinaryCount S.freeCount S.signature S.flag.ordinaryLimit
      D replay word).rooms (passive_of_projected arguments)
  have exactArray : array = w.table S.scaleCount S.ordinaryCount S.freeCount S.signature S.flag.ordinaryLimit D replay word := by
    rw [same]
    exact rooms.array_unique canonical sliced
  rw [← exactArray]
  exact ⟨E, X, rooms, seams, raw, evidence⟩

/-- Both weighted replay branches retain their native sweeps before
their arrays are identified with the carried table. -/
theorem NativeDispersalReplay.weighted {spec : MixedSpec} {cert : MixedCertificate kernel spec}
    {input : PrimitiveFlagMap (.mixed spec cert) C} (weighted : MixedWeightedCompatible input) :
    NativeDispersalReplay input word := by
  intro P B S free eligible D maps scales sub strict references replay arguments
  have swept : SweptWeightedReplay input word := by
    cases weighted with
    | fast damped G Φ fit order => exact fastReplay_withColumns damped G Φ fit input word order
    | small G fit order => exact smallReplay_withColumns G fit input word order
  obtain ⟨X, sweeps, rooms, seams, raw⟩ := swept eligible maps scales sub strict references replay arguments
  exact ⟨X.array, X.extension, X.dispersal X.array rfl, rooms, seams, raw, SweptReplayBounds.of_weighted X sweeps⟩

/-- Layer replays use their exact table and ready bounds. -/
theorem NativeRecipeReplay.layer {spec : LayerSpec} {rect : LayerRectification spec}
    {norm : LayerFormalNormalization rect} {size : LayerLibrarySize norm} {Φ : LayerComplexPassage size}
    {cert : LayerCertificate kernel spec} {input : PrimitiveFlagMap (.layer spec cert) C}
    (X : LayerChargeDescription Φ) (fit : size.Compatible cert)
    (w : PrimitiveOccurrence (.layer spec cert) input word) (same : w.table = layerRecipeTable X) :
    NativeRecipeReplay w := by
  intro P B S free eligible D maps scales sub strict references replay arguments _
  obtain ⟨E, Y, rooms, plan, raw, ready, pruned⟩ :=
    layer_readyRecipeReplay X fit w same eligible maps scales sub strict references replay arguments
  exact ⟨E, Y, rooms, plan, raw, SweptReplayBounds.of_ready ready pruned⟩

/-- The two weighted branches use the selected library's table and
the native sweep evidence. -/
theorem NativeRecipeReplay.weighted {spec : MixedSpec} {cert : MixedCertificate kernel spec}
    {input : PrimitiveFlagMap (.mixed spec cert) C} (weighted : MixedWeightedCompatible input)
    (library : RetestablePrimitiveLibrary (.mixed spec cert)) (source : PrimitiveLibraryForwardPlanSources library)
    (w : PrimitiveOccurrence (.mixed spec cert) input word) (same : w.table = table library) : NativeRecipeReplay w :=
  NativeDispersalReplay.atOccurrence (NativeDispersalReplay.weighted weighted) library source w same

#print axioms NativeDispersalReplay.atOccurrence
#print axioms NativeDispersalReplay.weighted
#print axioms NativeRecipeReplay.layer
#print axioms NativeRecipeReplay.weighted

end Hilbert16.CleanRoom.Refinement
