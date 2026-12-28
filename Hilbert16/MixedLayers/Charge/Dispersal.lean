import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Coverage
import Hilbert16.MixedLayers.Charge.Growth
import Hilbert16.MixedLayers.Charge.InnerBox
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate
import Hilbert16.MixedLayers.Charge.Pending.CoverageChart
import Hilbert16.MixedLayers.Charge.Pending.FamilyGrowth
import Hilbert16.MixedLayers.Charge.Pending.PlanFits
import Hilbert16.MixedLayers.Charge.Pending.PlanItems
import Hilbert16.MixedLayers.Charge.Pending.PlanKeeps
import Hilbert16.MixedLayers.Charge.Pending.RawDomainRetag
import Hilbert16.MixedLayers.Charge.Pending.Sources
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.Transitions
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.PacketTestControls
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.BackgroundJetsBounded
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventuallyMap
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LiftCoherence
import Hilbert16.OneRateLayers.Pending.RawBoundsPlanned
import Hilbert16.OneRateLayers.Pending.RawSafeEveryWindow
import Hilbert16.OneRateLayers.Pending.SameFamilyPlanned
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.RawPlanning
import Hilbert16.PacketCalculus.CanonicalRoom
/-!
# The flag dispersal of a charge chart

Raw bounds come from raw growth on whole bands, the transitions and the sources, which vanish since
every raw function is holomorphic; responses keep the controlled family and re-evaluate the chart
packets; growth on controlled families and coverage of far rooms complete the dispersal.

Source: `08-mixed.tex:438–517,1138–1423`; `03-separation.tex:91–205`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedChargeChart

variable (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)

/-- The selected threshold also covers each requested occurrence used
to pass from the raw bounds to the chart bounds.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158. -/
theorem plannedRawBounds_lower (harray : array = X.array) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (hT : T.Covers (X.plan array R').comparisons)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    ∃ B : RawPacketBounds T E', (∀ t ht,
      (B.transition t ht).truncation = (X.plan array R').truncation t ht) ∧
        ∀ i (z : ℂ), (T.test i).InWindow B.threshold z.re →
          (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z :=
  (exists_rawPacketBounds_planned T E' (fun i sign r _ => chartNormalization (E' i) sign r)
    (X.plan array R').truncation (eventually_scale_large T)
    (eventuallyInThreshold_mono (X.eventualGrowth array R' T seed E' hE)
      fun _ _ h => ⟨h.1, h.2.1, rawSafe_exists_of_every h.2.2⟩)
    (X.eventualTransitions_of_cases array R' T seed E' harray hT hE window)
    (X.eventualSources array R' T hT seed E' hE window)
    _ window.event)

/-- Raw bounds with the truncations of the chosen charge plan.
Source: 03-separation.tex:91–147 and 08-mixed.tex:438–517. -/
theorem plannedRawBounds (harray : array = X.array) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (hT : T.Covers (X.plan array R').comparisons)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    ∃ B : RawPacketBounds T E', ∀ t ht,
      (B.transition t ht).truncation = (X.plan array R').truncation t ht :=
  (X.plannedRawBounds_lower array harray R' T hT seed E' hE window).imp fun _ h => h.1

/-- The jets of the chart backgrounds are bounded on the working rooms of the plans. -/
theorem background_bounded (R' : PacketRequest m n k b) :
    ∃ M : ℝ, ∀ l, ∀ w ∈ (X.plan array R').working.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ (X.plan array R').working.ordinary.larger →
        ‖complexIndependentJet w (fun y => X.extension.background (complexOrdinaryPart y) l) x‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_background_jets_bound X.baseExtension X.radius_pos
    (fun z hz => (X.ball_inside (Metric.ball_subset_ball (by linarith [X.radius_pos]) hz)).1.1.1)
    (X.plan array R').working.derivatives
  refine ⟨M, fun l w hw x hx => hM l w hw x ?_⟩
  exact (X.boxRoom_sub (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _) (X.germ_mem_planRoom array _) hx).1).1.2

/-- Label growth on every controlled family with chart background evaluations. -/
theorem exists_familyGrowth :
    ∃ g : PacketRequest m n k b → ℝ, FamilyLabelGrowth (X.jet array) X.nodes_pos g :=
  ⟨fun L => (X.familyLabelGrowth array L).choose,
    fun R ι Tf Ev L hEv hL => (X.familyLabelGrowth array L).choose_spec.2 R ι Tf Ev hEv hL⟩

theorem plan_chart (R' : PacketRequest m n k b) :
    (X.plan array R').working.ordinary.larger ⊆ X.extension.domain :=
  fun _ hz => (X.boxRoom_sub (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _)
    (X.germ_mem_planRoom array _) hz).1).1.1.1.1.1

/-- The closed ordinary room of each planned request lies in the chart domain.
Source: 04-calculus.tex:46–53; 08-mixed.tex:1239–1246. -/
theorem plan_chart_closure (R' : PacketRequest m n k b) :
    closure (X.plan array R').working.ordinary.larger ⊆ X.extension.domain := by
  have inner : (X.plan array R').working.ordinary.larger ⊆ X.innerOrdinaryRoom.smaller := fun _ hz =>
    (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _) (X.germ_mem_planRoom array _) hz).2.2
  have box : X.innerOrdinaryRoom.larger ⊆ X.boxRoom :=
    PacketCalculus.canonicalRoom_larger_subset X.boxRoom X.boxRoom_open X.germ_mem_boxRoom
  exact fun _ hz => (X.boxRoom_sub (box (X.innerOrdinaryRoom.closure_inside
    (closure_mono inner hz)))).1.1.1.1.1

theorem plan_ordinary_room (R' : PacketRequest m n k b) (t : Space n)
    (ht : (fun j => (t j : ℂ)) ∈ (X.plan array R').working.ordinary.larger) :
    t ∈ ((X.jet array).toCore X.nodes_pos).ordinaryDomain :=
  fitPlanRoom_source _ _ (X.isOpen_planRoom array _) (X.germ_mem_planRoom array _)
    (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').ordinary_source t ht

/-- The flag dispersal of a charge chart with its terminal array.
See 08-mixed.tex:1138–1423 and 04-calculus.tex:90–109. -/
def dispersal (harray : array = X.array) : ChartDispersal A word array X.extension where
  toFlagRawJet := X.jet array
  nodes_pos := X.nodes_pos
  cutoff_values := fun c => nomatch c
  cutoff_tags := fun c => nomatch c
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
    (buildInitialSourcePlan_laterExtension ((X.jet array).toCore X.nodes_pos) (R := R') h)
  plan_keeps := X.plan_keeps array
  plan_fits := X.plan_fits array
  plan_items := X.plan_items array
  plan_held := X.plan_held array
  planned := plannedResponses_of_chart (X.jet array) X.nodes_pos (X.plan array) _ (by
      intro R ι Tf hrooms
      obtain ⟨H, hH, hcov⟩ := X.coverage array R Tf.commonBound
        (max Tf.bufferBound Tf.polylogBound) Tf.geometry_error
      exact ⟨H, hH, fun i => hcov (Tf.test i).errorFromStart (hrooms i) (Tf.geometry_bound i)
        ((Tf.buffer_bound i).trans (le_max_left _ _))
        ((Tf.polylog_bound i).trans (le_max_right _ _)) (Tf.errorFromStart_error_le i)⟩)
    (X.plan_chart array) (X.background_bounded array)
    (fun R' _ T hT _ seed E' hE window => X.plannedRawBounds array harray R' T hT seed E' hE window)
    (X.exists_familyGrowth array).choose_spec.shapeRep
    (fun c => c.elim) (fun c => c.elim) (fun c => c.elim)
    (X.raw_domain_retag array)
    (fun R' l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)
  chart_bounds := by
    intro R' ι T hT _hrooms Ev hEv
    obtain ⟨H, expr, raw⟩ := X.coverage array R' T.commonBound
      (max T.bufferBound T.polylogBound) T.geometry_error
    obtain ⟨seed, lifts, _, window⟩ := exists_chartSeed_of_coverage (X.jet array) X.nodes_pos T Ev H expr
      (fun i => raw (T.test i).errorFromStart (_hrooms i) (T.geometry_bound i)
        ((T.buffer_bound i).trans (le_max_left _ _)) ((T.polylog_bound i).trans (le_max_right _ _))
        (T.errorFromStart_error_le i)) (X.plan_chart array R') (X.raw_domain_retag array)
    choose E' hE _terminal using fun i => exists_chartReevaluation_with_terminalLift
      (X.jet array) X.nodes_pos (T.test i) (seed i) (fun c => c.elim) (fun c => c.elim) (fun c => c.elim)
    obtain ⟨B, _, covered⟩ := X.plannedRawBounds_lower array harray R' T hT seed E' hE window
    obtain ⟨D', _, _, _⟩ := exists_chartBounds_of_rawBounds (X.jet array) X.nodes_pos T seed E' hE
      (X.plan_chart array R') (X.background_bounded array R') B
      covered
      (X.plan array R').backgroundTruncation
      (fun l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)
      (X.plan array R').backgroundTruncation_terms
    exact ⟨E', ⟨D'⟩, fun i => (hE i).lift.trans (lifts i),
      fun i => ⟨(hEv i).1, (hE i).backgroundRaw_jet⟩⟩
  columnStructure := X.chartColumnStructure array harray
  growthBound := fun L => (X.exists_familyGrowth array).choose L.shapeRep
  growthBound_sameShape := shapeRep_comp_sameShape _
  growth := FamilyLabelGrowth.growthFrom (X.exists_familyGrowth array).choose_spec.shapeRep 0
  coverageBox := X.boxRoom
  coverageBox_open := X.boxRoom_open
  coverageBox_germ := X.germ_mem_boxRoom
  plan_coverageBox := fun R x hx =>
    (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _) (X.germ_mem_planRoom array _) hx).1
  family_coverage := by
    intro R ι Tf hrooms
    obtain ⟨H, hH, hcov⟩ := X.coverage array R Tf.commonBound
      (max Tf.bufferBound Tf.polylogBound) Tf.geometry_error
    exact ⟨H, hH, fun i => hcov (Tf.test i).errorFromStart (hrooms i) (Tf.geometry_bound i)
      ((Tf.buffer_bound i).trans (le_max_left _ _))
      ((Tf.polylog_bound i).trans (le_max_right _ _)) (Tf.errorFromStart_error_le i)⟩
  coverage := by
    intro R M p epsilon
    obtain ⟨H, hH, hcov⟩ := X.coverage array R M p epsilon
    refine ⟨H, hH, ?_⟩
    intro T hc hrooms
    rcases hc with ⟨_hbox, _hbackground, _him, _hjet, _hder, _hvert, _hfree,
      hM, hbuf, hpoly, herr, _href, _hord⟩
    exact hcov T.errorFromStart hrooms hM hbuf hpoly (T.errorFromStart_error_le _ herr)
  coverage_chart := X.coverage_chart array

/-- Packets of a charge chart with its terminal array. -/
theorem exists_construction :
    ∃ P : PrimitivePacketConstruction A word, P.core.tree.array = X.array := by
  obtain ⟨P, hP⟩ := (X.dispersal X.array rfl).exists_construction
  exact ⟨P, hP⟩

end MixedChargeChart

end Hilbert16.MixedLayers

#print axioms Hilbert16.MixedLayers.MixedChargeChart.dispersal
