import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.ChargeAbsentRoomGrowth
import Hilbert16.AdditiveA.Pending.ChargePlanBackground
import Hilbert16.AdditiveA.Pending.ChargePrefixData
import Hilbert16.AdditiveA.Pending.ChargeRootRoomGrowth
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventualGrowthOfRoom
import Hilbert16.OneRateLayers.Pending.RoomGrowthCover
import Hilbert16.OneRateLayers.Pending.SameFamilyPlanned
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.RawPlanning
/-!
# The controlled-family pieces of an additive charge dispersal

Prefix data with their estimates give the planned responses, the bounds on the
controlled families themselves, the family label growth and the coverage of a
chart dispersal: raw growth of the root, present and absent labels on whole bands,
the transitions and the sources give raw packet bounds with the plan's
truncations on every chart re-evaluation, hence differentiated bounds with the
plan's background truncations.

Source: `06-additive.tex:1209–1748`; `07-regular.tex:511–641`;
`03-separation.tex:91–112`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

theorem additiveLabel_rootCover (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (pd : AdditivePrefixData F n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) :
    j.val = 0 ∨ additiveLabelPresent X G word pd sign j α ∨
      additiveLabelAbsent X G word pd sign j α := by
  by_cases h0 : j.val = 0
  · exact Or.inl h0
  by_cases ha : labelAbsent_local (additiveTree X G word pd) sign ⟨j.castSucc, α⟩
  · exact Or.inr (Or.inr ⟨h0, ha⟩)
  · exact Or.inr (Or.inl ⟨h0, ha⟩)

theorem additivePrefixPlan_backgroundCutoff_pos (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (pd : AdditivePrefixData F n b) (R' : PacketRequest m n k b) (l : Fin m) (sign : Bool)
    (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word pd R').working.transitions)
    (matchAt : t.Matches sign j 0) :
    0 < ((additivePrefixPlan hmodel X G word pd R').backgroundTruncation l sign j t ht matchAt).cutoff := by
  show (0 : ℝ) < max 0 t.budget + 1
  positivity

/-- Raw-label bounds of an additive jet with estimated prefix data on every controlled family of
its plan on the common coverage window of a chart re-evaluation, with the plan's
truncations and every column.
Source: 03-separation.tex:91–147, 04-calculus.tex:95–158 and 06-additive.tex:1209–1460. -/
theorem additivePrefix_plannedRawBounds (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (pd : AdditivePrefixData F n b) (hpd : AdditivePrefixEstimates hmodel X G word pd)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word pd R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G)) (T.test i))
    (hT : T.Covers (additivePrefixPlan hmodel X G word pd R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (hE : ∀ i, ChartReevaluation (additivePrefixJet hmodel X G word pd) (additiveMap_nodes_pos hmodel G)
      (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    ∃ B : RawPacketBounds T E', (∀ t ht,
      (B.transition t ht).truncation = (additivePrefixPlan hmodel X G word pd R').truncation t ht) ∧
      B.EveryColumn ∧ ∀ i (z : ℂ), (T.test i).InWindow B.threshold z.re →
        (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z :=
  exists_rawPacketBounds_planned_everyColumn_with T E' (fun i sign r _ => chartNormalization (E' i) sign r)
    (additivePrefixPlan hmodel X G word pd R').truncation (eventually_scale_large T)
    (eventualGrowth_of_roomGrowth T E'
      (rawRoomGrowth_of_cover T E' (additive_rootRoomGrowth hmodel X G word pd R' T seed E' hE)
        (hpd.roomGrowth R' T seed E' hT hrooms hE)
        (additive_absentRoomGrowth hmodel X G word pd R' T seed E' hE)
        (additiveLabel_rootCover X G word pd)))
    (hpd.transitions R' T seed E' hT hrooms hE window) (hpd.sources R' T seed E' hT hrooms hE window)
    _ window.event

/-- Column certificates of an additive jet with estimated prefix data on the frame overlays of its plans
(`AdditivePrefixEstimates.columnStructure`).
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112,149–204`. -/
theorem additivePrefix_chartColumnStructure (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (pd : AdditivePrefixData F n b) (hpd : AdditivePrefixEstimates hmodel X G word pd) :
    NumericalChartColumnStructure (additivePrefixJet hmodel X G word pd) (additiveMap_nodes_pos hmodel G)
      (additivePrefixPlan hmodel X G word pd) :=
  hpd.columnStructure

/-- The prefix data of the additive dispersal with its estimates, its family growth bounds, and the planned
responses, controlled-family bounds, family label growth and room coverage of the resulting raw
jet and plans. Source: `06-additive.tex:1209–1748`. -/
theorem exists_additiveDispersalPieces (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    ∃ (pd : AdditivePrefixData F n b) (growthBound : PacketRequest m n k b → ℝ),
      PlannedResponsesOn ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G))
        (additivePrefixPlan hmodel X G word pd)
        (fun _ _ T => ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i)) growthBound ∧
      ChartFamilyBounds (additivePrefixJet hmodel X G word pd) (additiveMap_nodes_pos hmodel G)
        (additivePrefixPlan hmodel X G word pd) ∧
      FamilyLabelGrowth (additivePrefixJet hmodel X G word pd) (additiveMap_nodes_pos hmodel G)
        growthBound ∧
      ChartCoverage (additivePrefixJet hmodel X G word pd) (additiveMap_nodes_pos hmodel G)
        (additivePrefixPlan hmodel X G word pd) ∧
      AdditivePrefixEstimates hmodel X G word pd ∧
      ∀ R R' : PacketRequest m n k b, R.SameGrowthShape R' → growthBound R = growthBound R' := by
  obtain ⟨pd, hpd⟩ := exists_additivePrefixData hmodel X G word
  obtain ⟨g, hg⟩ := hpd.growth
  refine ⟨pd, fun L => g L.shapeRep, ?_, ?_, hg.shapeRep, hpd.coverage, hpd,
    shapeRep_comp_sameShape g⟩
  · exact plannedResponses_of_chart _ _ _ (fun L => g L.shapeRep) (by
      intro R ι Tf hrooms
      obtain ⟨H, hH, hcov⟩ := hpd.coverage R Tf.commonBound
        (max Tf.bufferBound Tf.polylogBound) Tf.geometry_error
      exact ⟨H, hH, fun i => hcov (Tf.test i).errorFromStart (hrooms i) (Tf.geometry_bound i)
        ((Tf.buffer_bound i).trans (le_max_left _ _))
        ((Tf.polylog_bound i).trans (le_max_right _ _)) (Tf.errorFromStart_error_le i)⟩)
      (additiveRequestPlan_chart hmodel X G word (additiveChartData G) pd)
      (additivePrefixPlan_background_bounded hmodel X G word pd)
      (fun R' _ T hT hrooms seed E' hE window =>
        (additivePrefix_plannedRawBounds hmodel X G word pd hpd R' T seed E' hT hrooms hE window).imp
          fun _ h => h.1)
      hg.shapeRep hpd.cutoff_domain hpd.cutoff_tag hpd.cutoff_value
      hpd.raw_domain_retag (additivePrefixPlan_backgroundCutoff_pos hmodel X G word pd)
  · intro R' ι T hT hrooms Ev hEv
    obtain ⟨H, expr, raw⟩ := hpd.coverage R' T.commonBound
      (max T.bufferBound T.polylogBound) T.geometry_error
    obtain ⟨seed, lifts, _, window⟩ := exists_chartSeed_of_coverage
      (additivePrefixJet hmodel X G word pd) (additiveMap_nodes_pos hmodel G) T Ev H expr
      (fun i => raw (T.test i).errorFromStart (hrooms i) (T.geometry_bound i)
        ((T.buffer_bound i).trans (le_max_left _ _)) ((T.polylog_bound i).trans (le_max_right _ _))
        (T.errorFromStart_error_le i))
      (additiveRequestPlan_chart hmodel X G word (additiveChartData G) pd R') hpd.raw_domain_retag
    choose E' hE _terminal using fun i => exists_chartReevaluation_with_terminalLift
      (additivePrefixJet hmodel X G word pd) (additiveMap_nodes_pos hmodel G) (T.test i) (seed i)
      (fun c r => (hpd.cutoff_domain c r).symm.subset) hpd.cutoff_tag hpd.cutoff_value
    obtain ⟨B, _, _, cover⟩ :=
      additivePrefix_plannedRawBounds hmodel X G word pd hpd R' T seed E' hT hrooms hE window
    obtain ⟨Dd, _, _, _⟩ := exists_chartBounds_of_rawBounds (additivePrefixJet hmodel X G word pd)
      (additiveMap_nodes_pos hmodel G) T seed E' hE
      (additiveRequestPlan_chart hmodel X G word (additiveChartData G) pd R')
      (additivePrefixPlan_background_bounded hmodel X G word pd R') B
      cover
      (additivePrefixPlan hmodel X G word pd R').backgroundTruncation
      (additivePrefixPlan_backgroundCutoff_pos hmodel X G word pd R')
      (additivePrefixPlan hmodel X G word pd R').backgroundTruncation_terms
    exact ⟨E', ⟨Dd⟩, fun i => (hE i).lift.trans (lifts i),
      fun i => ⟨(hEv i).1, fun l sign α w z hz => (hE i).backgroundRaw_jet l sign α w z hz⟩⟩

end Hilbert16.AdditiveA
