import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerBoxRoomGerm
import Hilbert16.OneRateLayers.Pending.LayerBoxRoomOpen
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxRoomGerm
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.RawPackets.CanonicalAdditiveDispersal
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.AdditivePlanUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedAdditiveRows
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveTerminalRetest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedLayerPlanUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedStablePlanUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedAdditiveFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedOneRateFamily
/-! # The replays of layers, stable blocks and additive kernels

The construction data of these primitives do not depend on the flag. The
same data give the dispersal of the projected primitive, and its support has
no exponent at an inserted node.
Source: `06-additive.tex:1209–1748`, `07-regular.tex:433–679`, `04-calculus.tex:1107–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.RawPackets Hilbert16.AdditiveA

variable {a m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {K : ScalarKernel a}

/-- Every layer is replayed by the same construction data.
Source: `07-regular.tex:433–641`, `04-calculus.tex:1107–1144`. -/
theorem layerReplay {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} (X : LayerChargeDescription Φ)
    (cert : LayerCertificate K S) (compatible : B.Compatible cert) (A : PrimitiveFlagMap (.layer S cert) C)
    (word : List (Fin a)) : PrimitiveReplay A word := by
  intro P V S free eligible D maps scales sub strict references A' arguments
  obtain ⟨R,node,_,_,projection,zero⟩ := exists_passiveRetest_on_chart eligible maps scales sub strict references arguments
  exact ⟨_,_,layerChartDispersal X cert compatible A' word (layer_chartColumnStructure X cert compatible A' word),
    ⟨.layer X cert compatible A' word,fun forward => forward,fun sliced => sliced,
      layer_chartFramed_with_cohortPlanTrace X cert compatible A' word⟩,
    fun W T Ev => layer_unused_on_retested_plan X compatible R node word
      (layer_terminal_retest X compatible R node projection zero word)
      (retest_chart_projection S free eligible).1 W Ev,
    ⟨_,isOpen_layerBoxRoom B (layerChartData A'),germ_mem_layerBoxRoom B compatible (layerChartData A'),
      fun j inserted => layer_unusedFamily X compatible R node word
        (layer_terminal_retest X compatible R node projection zero word)
        (retest_chart_projection S free eligible).1 j inserted⟩⟩

/-- Every stable block is replayed by the same construction data.
Source: `07-regular.tex:433–641`, `04-calculus.tex:1107–1144`. -/
theorem stableReplay {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B} (X : StableChargeDescription Φ)
    (cert : StableCertificate K S) (compatible : B.Compatible cert) (A : PrimitiveFlagMap (.stable S cert) C)
    (word : List (Fin a)) : PrimitiveReplay A word := by
  intro P V S free eligible D maps scales sub strict references A' arguments
  obtain ⟨R,node,_,_,projection,zero⟩ := exists_passiveRetest_on_chart eligible maps scales sub strict references arguments
  exact ⟨_,_,stableChartDispersal X cert compatible A' word (stable_chartColumnStructure X cert compatible A' word),
    ⟨.stable X cert compatible A' word,fun forward => forward,fun sliced => sliced,
      stable_chartFramed_with_cohortPlanTrace X cert compatible A' word⟩,
    fun W T Ev => stable_unused_on_retested_plan X compatible R node word
      (stable_terminal_retest X compatible R node projection zero word)
      (retest_chart_projection S free eligible).1 W Ev,
    ⟨_,isOpen_stableBoxRoom B (stableChartData A'),germ_mem_stableBoxRoom B compatible (stableChartData A'),
      fun j inserted => stable_unusedFamily X compatible R node word
        (stable_terminal_retest X compatible R node projection zero word)
        (retest_chart_projection S free eligible).1 j inserted⟩⟩

/-- Every additive kernel is replayed by its canonical construction.
Source: `06-additive.tex:1209–1748`, `04-calculus.tex:1107–1144`. -/
theorem additiveReplay {model : PrimitiveCertificate K} (additive : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (A : PrimitiveFlagMap model C) (word : List (Fin a)) :
    PrimitiveReplay A word := by
  intro P V S free eligible D maps scales sub strict references A' arguments
  obtain ⟨R,node,_⟩ := exists_passiveRetest_on_chart eligible maps scales sub strict references arguments
  have rows : AdditiveRows additive A A' R.oldNode :=
    AdditiveRows.of_retest additive R fun i dependent => by
      rw [node]
      exact S.old_dependent i dependent
  refine ⟨_,_,canonicalAdditiveChartDispersal additive X A' word,
    ⟨.additive additive X A' word,fun forward => forward,fun sliced => sliced,
      canonicalAdditive_chartFramed_with_cohortPlanTrace additive X A' word⟩,fun W T Ev => ?_,
    ⟨_,Metric.isOpen_ball,Metric.mem_ball_self (additiveOrdRadius_pos X A'),
      fun j inserted => additive_unusedFamily rows X word (node.symm ▸ inserted)⟩⟩
  rw [← node]
  exact additive_unused_on_plan rows X word W Ev

#print axioms layerReplay
#print axioms stableReplay
#print axioms additiveReplay

end Hilbert16.CleanRoom.Refinement
