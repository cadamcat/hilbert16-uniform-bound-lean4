import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DispersalChartLeaf
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.TerminalAtlas.RootAdapter.Pending.FixedRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.LayerRecipeTable
import Hilbert16.TerminalAtlas.RootAdapter.Pending.LayerReplayLeaf
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
/-! # The retained layer table on a common recipe chart

A layer occurrence that carries the layer extraction table replays
that entry on the projected chart. Its dispersal retains its native
plans and all-ready bounds for the common chart selection.
Source: `04-calculus.tex:95–127,1107–1137`; `07-regular.tex:433–679`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.RawPackets
open Joint JointGrowth

variable {a m n k : ℕ} {kernel : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {spec : LayerSpec} {rect : LayerRectification spec} {norm : LayerFormalNormalization rect}
  {size : LayerLibrarySize norm} {Φ : LayerComplexPassage size} {cert : LayerCertificate kernel spec}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b} {input : PrimitiveFlagMap (.layer spec cert) C}
  {word : List (Fin a)} {S : FlagSaturation (packetOrdinaryFlag P.core A)}
  {free : Fin k ↪o Fin S.freeCount} {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}

/-- Use the carried layer table itself to supply the common recipe
selection with the refined dispersal and its native estimates. -/
theorem layer_readyRecipeReplay (X : LayerChargeDescription Φ) (fit : size.Compatible cert)
    (w : PrimitiveOccurrence (.layer spec cert) input word)
    (table : w.table = layerRecipeTable X)
    (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D.domain C.domain)
    (scales : ∀ x ∈ D.domain, ∀ j, D.scale x (S.oldNode j) = C.scale (project S free x) j)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (references : ∀ q, project S free (D.reference q) = C.reference (sub q))
    (replay : PrimitiveFlagMap (.layer spec cert) D)
    (arguments : replay.arguments = input.arguments ∘ project S free) :
    ∃ (E : FlagChartExtension D)
      (Y : ChartDispersal replay word
        (w.table S.scaleCount S.ordinaryCount S.freeCount S.signature S.flag.ordinaryLimit D replay word) E),
      DispersalRooms free Y ∧ PlanSeams S.oldNode Y ∧ RawSeams S.oldNode Y ∧
        DispersalLeaf Y ∧ ZeroPrefixPruned Y.core := by
  rw [table]
  exact ⟨_, layerChartDispersal X cert fit replay word (layer_chartColumnStructure X cert fit replay word),
    layerReplay_withLeaf X fit word eligible maps scales sub strict references arguments⟩

#print axioms layer_readyRecipeReplay

end Hilbert16.CleanRoom.Refinement
