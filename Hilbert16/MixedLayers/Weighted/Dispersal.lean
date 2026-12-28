import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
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
import Hilbert16.MixedLayers.ChartBounds
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Growth
import Hilbert16.MixedLayers.Weighted.InnerBox
import Hilbert16.MixedLayers.Weighted.Pending.BinCover
import Hilbert16.MixedLayers.Weighted.Pending.BinPartition
import Hilbert16.MixedLayers.Weighted.Pending.BinRangeContainment
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightFar
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSmooth
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSupport
import Hilbert16.MixedLayers.Weighted.Pending.ControlledCoverage
import Hilbert16.MixedLayers.Weighted.Pending.CoverageChart
import Hilbert16.MixedLayers.Weighted.Pending.FamilyCoverageOfControls
import Hilbert16.MixedLayers.Weighted.Pending.FamilyGrowth
import Hilbert16.MixedLayers.Weighted.Pending.FarBins
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure
import Hilbert16.MixedLayers.Weighted.Pending.PlanFits
import Hilbert16.MixedLayers.Weighted.Pending.PlanItems
import Hilbert16.MixedLayers.Weighted.Pending.PlanKeeps
import Hilbert16.MixedLayers.Weighted.Pending.PlannedRawBounds
import Hilbert16.MixedLayers.Weighted.Pending.RawDomainRetag
import Hilbert16.MixedLayers.Weighted.Pending.Sources
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.Transitions
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.BackgroundJetsBounded
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.LeafComponentRoom
import Hilbert16.OneRateLayers.Pending.LiftCoherence
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmall
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.RawPlanning
import Hilbert16.PacketCalculus.CanonicalRoom
/-!
# The flag dispersal of a charge chart

Raw bounds come from raw growth on whole bands, the transitions and supported cutoff sources; responses keep the controlled family and re-evaluate the chart
packets; growth on controlled families and coverage of far rooms complete the dispersal.

Source: `08-mixed.tex:1138–1423`; `03-separation.tex:91–205`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A) (array : PairedArray m n b)

/-- Raw-label bounds on every controlled family of a plan, with the plan's truncations. -/
theorem plannedRawBounds (harray : array = X.array) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (hT : T.Covers (X.plan array R').comparisons)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    ∃ B : RawPacketBounds T E', ∀ t ht,
      (B.transition t ht).truncation = (X.plan array R').truncation t ht :=
  (X.plannedRawBounds_lower array harray R' T hT hrooms seed E' hE window).imp fun _ h => h.1

/-- The jets of the chart backgrounds are bounded on the working rooms of the plans. -/
theorem background_bounded (R' : PacketRequest m n k b) :
    ∃ M : ℝ, ∀ l, ∀ w ∈ (X.plan array R').working.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ (X.plan array R').working.ordinary.larger →
        ‖complexIndependentJet w (fun y => X.extension.background (complexOrdinaryPart y) l) x‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_background_jets_bound X.baseExtension X.radius_pos
    (fun z hz => (X.ball_inside (Metric.ball_subset_ball (by linarith [X.radius_pos]) hz)).1.1.1)
    (X.plan array R').working.derivatives
  refine ⟨M, fun l w hw x hx => hM l w hw x ?_⟩
  exact (X.boxRoom_sub (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _) (X.germ_mem_planRoom array _) hx).1).2

/-- Label growth on every controlled family of jet order at least two and side weight at least
`2 + X.extraWeight`, with the chart rooms and chart background evaluations. -/
theorem exists_familyGrowth :
    ∃ g : PacketRequest m n k b → ℝ,
      FamilyLabelGrowthFrom (X.jet array) X.nodes_pos 2 (2 + X.extraWeight) g :=
  ⟨fun L => (X.familyLabelGrowth array L).choose,
    fun R ι Tf Ev L hjet hside hrooms hEv hL =>
      (X.familyLabelGrowth array L).choose_spec.2 R ι Tf Ev hjet hside hrooms hEv hL⟩

theorem plan_chart (R' : PacketRequest m n k b) :
    (X.plan array R').working.ordinary.larger ⊆ X.extension.domain :=
  fun _ hz => (X.boxRoom_sub (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _)
    (X.germ_mem_planRoom array _) hz).1).1.1.1.1

/-- The closed ordinary room of each planned request lies in the chart domain.
Source: 04-calculus.tex:46–53; 08-mixed.tex:1239–1246. -/
theorem plan_chart_closure (R' : PacketRequest m n k b) :
    closure (X.plan array R').working.ordinary.larger ⊆ X.extension.domain := by
  have inner : (X.plan array R').working.ordinary.larger ⊆ X.innerOrdinaryRoom.smaller := fun _ hz =>
    (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _) (X.germ_mem_planRoom array _) hz).2.2
  have box : X.innerOrdinaryRoom.larger ⊆ X.boxRoom :=
    PacketCalculus.canonicalRoom_larger_subset X.boxRoom X.boxRoom_open X.germ_mem_boxRoom
  exact fun _ hz => (X.boxRoom_sub (box (X.innerOrdinaryRoom.closure_inside
    (closure_mono inner hz)))).1.1.1.1

theorem plan_ordinary_room (R' : PacketRequest m n k b) (t : Space n)
    (ht : (fun j => (t j : ℂ)) ∈ (X.plan array R').working.ordinary.larger) :
    t ∈ ((X.jet array).toCore X.nodes_pos).ordinaryDomain :=
  fitPlanRoom_source (raisePlanJetOrder
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest 2) _
    (X.isOpen_planRoom array _) (X.germ_mem_planRoom array _)
    (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').ordinary_source t ht

/-- The flag dispersal of a charge chart with its terminal array.
See 08-mixed.tex:1138–1423 and 04-calculus.tex:90–109. -/
def dispersal (harray : array = X.array) : ChartDispersal A word array X.extension where
  toFlagRawJet := X.jet array
  nodes_pos := X.nodes_pos
  cutoff_values := fun _ _ _ => rfl
  cutoff_tags := fun _ t => ⟨t, rfl, fun _ => subset_rfl⟩
  plan := X.plan array
  plan_joins := fun _ => rfl
  ordinary_room := X.plan_ordinary_room array
  ordinary_chart := X.plan_chart array
  ordinary_chart_closure := X.plan_chart_closure array
  coherenceOrder := 0
  coherence := packetCoherence_of_injective_lift _ (fun _ _ h => h) _
  plan_comparisons := fun _ => rfl
  plan_later := fun _ R' h => fitPlanRoom_later _ _ (X.isOpen_planRoom array _)
    (X.germ_mem_planRoom array _) h
    (raisePlanJetOrder_later _ 2
      (buildInitialSourcePlan_laterExtension ((X.jet array).toCore X.nodes_pos) (R := R') h))
  plan_keeps := X.plan_keeps array
  plan_fits := X.plan_fits array
  plan_items := X.plan_items array
  plan_held := X.plan_held array
  planned := plannedResponses_of_chart_from (X.jet array) X.nodes_pos (X.plan array) _ 2 (X.plan_jetOrder array)
    (2 + X.extraWeight) (X.extra_sideWeight array)
    (X.familyCoverage_of_controlled array (X.controlledCoverage array))
    (X.plan_chart array) (X.background_bounded array)
    (fun R' _ T hT hrooms seed E' hE window => X.plannedRawBounds array harray R' T hT hrooms seed E' hE window)
    (X.exists_familyGrowth array).choose_spec.shapeRep
    (fun _ _ => rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)
    (X.raw_domain_retag array)
    (fun R' l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)
  chart_bounds := by
    intro R ι T hT rooms Ev bg
    obtain ⟨H, expr, covered⟩ :=
      X.familyCoverage_of_controlled array (X.controlledCoverage array) R T rooms
    obtain ⟨seed, lifts, terminal, window⟩ :=
      exists_chartSeed_of_coverage (X.jet array) X.nodes_pos T Ev H expr covered
        (X.plan_chart array R) (X.raw_domain_retag array)
    choose out replay retained using fun i =>
      exists_chartReevaluation_with_terminalLift (X.jet array) X.nodes_pos (T.test i)
        (seed i) (fun _ _ => Set.Subset.rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)
    obtain ⟨B, _, ready⟩ := X.plannedRawBounds_lower array harray R T hT rooms seed out replay window
    obtain ⟨bounds, _⟩ := exists_chartBounds_of_rawBounds (X.jet array) X.nodes_pos T seed out
      replay (X.plan_chart array R) (X.background_bounded array R) B
      ready
      (X.plan array R).backgroundTruncation
      (fun l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)
      (X.plan array R).backgroundTruncation_terms
    exact ⟨out, ⟨bounds⟩, fun i => (replay i).lift.trans (lifts i),
      fun i => ⟨(bg i).1, (replay i).backgroundRaw_jet⟩⟩
  columnStructure := X.numericalColumnStructure array harray
  growthBound := fun L => (X.exists_familyGrowth array).choose L.shapeRep
  growthBound_sameShape := shapeRep_comp_sameShape _
  growthJetOrder := 2
  plan_growthJetOrder := X.plan_jetOrder array
  growthSideWeight := 2 + X.extraWeight
  plan_growthSideWeight := X.extra_sideWeight array
  growth := (X.exists_familyGrowth array).choose_spec.shapeRep
  coverageBox := X.boxRoom
  coverageBox_open := X.boxRoom_open
  coverageBox_germ := X.germ_mem_boxRoom
  plan_coverageBox := fun R x hx =>
    (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _) (X.germ_mem_planRoom array _) hx).1
  family_coverage := X.familyCoverage_of_controlled array (X.controlledCoverage array)
  coverage := X.controlledCoverage array
  coverage_chart := X.coverage_chart array

/-- Packets of a charge chart with its terminal array. -/
theorem exists_construction :
    ∃ P : PrimitivePacketConstruction A word, P.core.tree.array = X.array := by
  obtain ⟨P, hP⟩ := (X.dispersal X.array rfl).exists_construction
  exact ⟨P, hP⟩

end MixedWeightedChart

end Hilbert16.MixedLayers
