import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.CleanRoom.Calculus.LayerChartTraceBounds
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedOneRateFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveTerminalRetest
/-! # The exact dispersal of the replayed layer

The retest uses the same layer construction with the projected free and
ordinary inputs. Its native plans and raw identities are carried together
before selecting the smaller chart.
Source: `04-calculus.tex:90–122,1107–1137`; `07-regular.tex:433–679`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.RawPackets
open Hilbert16.CleanRoom.JointGrowth

variable {a m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {K : ScalarKernel a} {spec : LayerSpec} {rect : LayerRectification spec} {norm : LayerFormalNormalization rect}
  {size : LayerLibrarySize norm} {Φ : LayerComplexPassage size} {cert : LayerCertificate K spec}
  {A : PrimitiveFlagMap (.layer spec cert) D}
  {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)} {free : Fin k ↪o Fin S.freeCount}
  {D' : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {A' : PrimitiveFlagMap (.layer spec cert) D'}

theorem layerReplay_withLeaf (X : LayerChargeDescription Φ) (fit : size.Compatible cert)
    (word : List (Fin a)) (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D'.domain D.domain)
    (scales : ∀ x ∈ D'.domain, ∀ j, D'.scale x (S.oldNode j) = D.scale (project S free x) j)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (references : ∀ q, project S free (D'.reference q) = D.reference (sub q))
    (arguments : A'.arguments = A.arguments ∘ project S free) :
    let Y := layerChartDispersal X cert fit A' word (layer_chartColumnStructure X cert fit A' word)
    DispersalRooms free Y ∧ PlanSeams S.oldNode Y ∧ RawSeams S.oldNode Y ∧
      DispersalLeaf Y ∧ ZeroPrefixPruned Y.core := by
  intro Y
  obtain ⟨R, node, _, _, projection, zero⟩ := exists_passiveRetest_on_chart eligible maps scales sub strict references arguments
  have terminal := layer_terminal_retest X fit R node projection zero word
  have base := (retest_chart_projection S free eligible).1
  refine ⟨⟨.layer X cert fit A' word, fun h => h, fun h => h,
      layer_chartFramed_with_cohortPlanTrace X cert fit A' word⟩,
    fun W T Ev => layer_unused_on_retested_plan X fit R node word terminal base W Ev,
    ⟨_, isOpen_layerBoxRoom size (layerChartData A'), germ_mem_layerBoxRoom size fit (layerChartData A'),
      fun j untouched => layer_unusedFamily X fit R node word terminal base j untouched⟩,
    layerDispersal_leaf X cert fit A' word _, layerCore_zeroPrefixPruned X cert fit A' word⟩

end Hilbert16.CleanRoom.Refinement
