import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeDispersal
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.DispersalPieces
import Hilbert16.AdditiveA.Pending.ChargePlanBackground
import Hilbert16.AdditiveA.Pending.ChargePrefixData
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure
import Hilbert16.AdditiveA.Pending.PrefixCoverage
import Hilbert16.AdditiveA.Pending.PrefixCoverageChart
import Hilbert16.AdditiveA.Pending.PrefixPlanFits
import Hilbert16.AdditiveA.Pending.PrefixPlanItems
import Hilbert16.AdditiveA.Pending.PrefixPlanKeeps
import Hilbert16.AdditiveA.Pending.PrefixRawRetag
import Hilbert16.AdditiveA.Pending.PrefixRoomKeeps
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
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
import Hilbert16.MixedLayers.PacketTestControls
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.SameFamilyPlanned
import Hilbert16.RawPackets.ChartCohortResponses
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.CoveredFamilyChartResponse
/-! # Additive dispersals with a fixed canonical prefix

The prefix is fixed before the numerical growth bound and all smaller chart
packets are selected. Its room function therefore remains the canonical one
through the dispersal and its retained plan trace.
Source: `06-additive.tex:1209–1748`; `03-separation.tex:91–112`;
`04-calculus.tex:90–158`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.AdditiveA

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The canonical prefix carries the same named component estimates as the
additive prefix existence theorem. The prefix is fixed before any growth bound
or chart restriction is selected. Source: `06-additive.tex:1209–1748`. -/
theorem canonicalAdditivePrefixEstimates (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    AdditivePrefixEstimates hmodel X G word (additivePrefixData_mk hmodel X G word) := by
  exact
    { cutoff_domain := fun _ _ => rfl
      cutoff_tag := fun _ t => ⟨t, rfl⟩
      cutoff_value := fun _ _ _ => rfl
      room_closure := closure_additivePrefixOrdRoom X G
      raw_domain_retag := additivePrefix_raw_domain_retag hmodel X G word
      roomGrowth := additivePrefix_roomGrowth hmodel X G word
      transitions := additivePrefix_transitions hmodel X G word
      sources := additivePrefix_sources hmodel X G word
      growth := additivePrefix_growth hmodel X G word
      coverage := additivePrefix_coverage hmodel X G word
      coverage_chart := additivePrefix_coverage_chart hmodel X G word
      columnStructure := additivePrefix_columnStructure hmodel X G word
      prefix_room_keeps := additivePrefix_room_keeps hmodel X G word }

/-- The growth bound and dispersal estimates are chosen for the fixed canonical
prefix. Source: `06-additive.tex:1209–1748`. -/
theorem exists_canonicalAdditiveDispersalPieces (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    let pd := additivePrefixData_mk hmodel X G word
    ∃ growthBound : PacketRequest m n k b → ℝ,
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
  let pd := additivePrefixData_mk hmodel X G word
  let hpd := canonicalAdditivePrefixEstimates hmodel X G word
  obtain ⟨g, hg⟩ := hpd.growth
  refine ⟨fun L => g L.shapeRep, ?_, ?_, hg.shapeRep, hpd.coverage, hpd,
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

/-- Assemble the additive dispersal with its prefix already fixed. -/
def canonicalAdditiveChartDispersal (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    ChartDispersal G word (additiveATerminalArray X.terminal G word) (additiveChartExtension G) :=
  let pieces := exists_canonicalAdditiveDispersalPieces hmodel X G word
  let pd := additivePrefixData_mk hmodel X G word
  let growthBound := pieces.choose
  let hpieces := pieces.choose_spec
  let J := additivePrefixJet hmodel X G word pd
  let hm := additiveMap_nodes_pos hmodel G
  let plan := additivePrefixPlan hmodel X G word pd
  { toFlagRawJet := J
    nodes_pos := hm
    cutoff_values := hpieces.2.2.2.2.1.cutoff_value
    cutoff_tags := by
      intro c t
      obtain ⟨r, hr⟩ := hpieces.2.2.2.2.1.cutoff_tag c t
      refine ⟨r, hr, ?_⟩
      intro s x hx
      change x ∈ (pd.cutoff c).domain r
      rw [hpieces.2.2.2.2.1.cutoff_domain c r]
      change x ∈ (pd.cutoff c).domain s at hx
      rwa [hpieces.2.2.2.2.1.cutoff_domain c s] at hx
    coverageBox := (additiveChartExtension G).domain
    coverageBox_open := (additiveChartExtension G).domain_open
    coverageBox_germ := (additiveChartExtension G).ball_domain b
      (Metric.mem_ball_self (additiveChartExtension G).radius_positive)
    plan := plan
    plan_joins := fun _ => rfl
    ordinary_room := additiveRequestPlan_ordinary_room hmodel X G word (additiveChartData G) pd
    ordinary_chart := additiveRequestPlan_chart hmodel X G word (additiveChartData G) pd
    ordinary_chart_closure := additiveRequestPlan_closure hmodel X G word (additiveChartData G) pd
      hpieces.2.2.2.2.1.room_closure
    plan_coverageBox := additiveRequestPlan_chart hmodel X G word (additiveChartData G) pd
    coherenceOrder := 0
    coherence := packetCoherence_of_injective_lift_local (J.toCore hm) (fun _ _ h => h) plan
    plan_comparisons := fun _ => rfl
    plan_later := fun _ _ h => additiveRequestPlan_later hmodel X G word (additiveChartData G) pd h
    plan_keeps := additivePrefixPlan_keeps hmodel X G word pd hpieces.2.2.2.2.1
    plan_fits := additivePrefixPlan_fits hmodel X G word pd
    plan_items := additivePrefixPlan_items hmodel X G word pd
    plan_held := additiveRequestPlan_held hmodel X G word (additiveChartData G) pd
    growthBound := growthBound
    growthBound_sameShape := hpieces.2.2.2.2.2
    planned := hpieces.1
    chart_bounds := hpieces.2.1
    columnStructure := additivePrefix_chartColumnStructure hmodel X G word pd hpieces.2.2.2.2.1
    growth := Hilbert16.OneRateLayers.FamilyLabelGrowth.growthFrom hpieces.2.2.1 0
    family_coverage := by
      intro R ι Tf hrooms
      obtain ⟨H, hH, hcov⟩ := hpieces.2.2.2.1 R Tf.commonBound
        (max Tf.bufferBound Tf.polylogBound) Tf.geometry_error
      exact ⟨H, hH, fun i => hcov (Tf.test i).errorFromStart (hrooms i) (Tf.geometry_bound i)
        ((Tf.buffer_bound i).trans (le_max_left _ _))
        ((Tf.polylog_bound i).trans (le_max_right _ _)) (Tf.errorFromStart_error_le i)⟩
    coverage := by
      intro R M p epsilon
      obtain ⟨H, hH, hcov⟩ := hpieces.2.2.2.1 R M p epsilon
      refine ⟨H, hH, ?_⟩
      intro T hc hrooms
      rcases hc with ⟨_hbox, _hbackground, _him, _hjet, _hder, _hvert, _hfree,
        hM, hbuf, hpoly, herr, _href, _hord⟩
      exact hcov T.errorFromStart hrooms hM hbuf hpoly (T.errorFromStart_error_le _ herr)
    coverage_chart := hpieces.2.2.2.2.1.coverage_chart }

/-- The same canonical prefix and chosen growth bound supply all cohort
responses. Source: `06-additive.tex:1209–1748`. -/
theorem canonicalAdditive_cohortPlannedResponses (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    let Y := canonicalAdditiveChartDispersal hmodel X G word
    ChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound := by
  let pieces := exists_canonicalAdditiveDispersalPieces hmodel X G word
  let pd := additivePrefixData_mk hmodel X G word
  let growthBound := pieces.choose
  let hpieces := pieces.choose_spec
  let hpd := hpieces.2.2.2.2.1
  change ChartCohortPlannedResponses (additivePrefixJet hmodel X G word pd)
    (additiveMap_nodes_pos hmodel G) (additivePrefixPlan hmodel X G word pd) growthBound
  intro β member
  exact chartResponse_of_covered_family _ _ member _ growthBound
    0 (fun _ => Nat.zero_le _) 0 (fun _ => (PacketRequest.minimumSideWeight_positive _).le)
    (additiveRequestPlan_chart hmodel X G word (additiveChartData G) pd)
    (additivePrefixPlan_background_bounded hmodel X G word pd)
    (fun R' _ T hT hrooms seed E' hE window =>
      (additivePrefix_plannedRawBounds hmodel X G word pd hpd R' T seed E' hT hrooms hE window).imp
        fun _ h => h.1)
    (hpieces.2.2.1.growthFrom 0) hpd.cutoff_domain hpd.cutoff_tag hpd.cutoff_value
    hpd.raw_domain_retag (additivePrefixPlan_backgroundCutoff_pos hmodel X G word pd)

/-- Keep the same canonical prefix and complete plan on every smaller chart
packet. Source: `06-additive.tex:1209–1748`; `04-calculus.tex:90–158`. -/
theorem canonicalAdditive_chartFramed_with_cohortPlanTrace
    (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    ChartFramedWithCohortPlanTrace (canonicalAdditiveChartDispersal hmodel X G word) :=
  (canonicalAdditiveChartDispersal hmodel X G word).chartFramed_with_cohortPlanTrace
    (canonicalAdditive_cohortPlannedResponses hmodel X G word)
    (canonicalAdditivePrefixEstimates hmodel X G word).raw_domain_retag

end Hilbert16.RawPackets
