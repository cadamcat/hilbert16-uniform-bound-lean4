import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.PacketTestControls
import Hilbert16.MixedLayers.Pending.PacketTestControlsBackground
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Pending.PathSupplyFreeRules
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
import Hilbert16.OneRateLayers.Pending.AtlasRegime
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.NumericalControl
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Pending.ComplexifyBall
import Hilbert16.OneRateLayers.Pending.LiftCoherence
import Hilbert16.OneRateLayers.Pending.RefinesTrans
import Hilbert16.OneRateLayers.PlanRoom
/-! # The concrete core and plan of a chart-frame packet

The chart-frame factory retains the chart dispersal's actual core and plan,
so statements about its raw representatives can be transported to the same
packet rather than inferred from its real central function.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.ChartDispersal

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The same concrete construction retains both source laws, the original
response and the growth constants before its witness is selected. Starts
for smaller rooms may depend on the individual member.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,90–158. -/
theorem exists_chartFramePacket_with_completeSourceRetention (X : ChartDispersal A word array E) :
    ∃ Q : ChartFramePacket A word E X.freeDomain,
      (Q.core = X.core ∧ HEq Q.data.plan X.plan ∧
      HEq Q.data.familyRooms (fun (R : PacketRequest m n k b) (ι : Type)
        (A : ControlledPacketTests F b (X.plan R).working ι) =>
        ∀ i, ChartTestRooms E (A.test i)) ∧ Q.core.tree.array = array ∧
      (∀ t, Q.core.transitionDomains t = []) ∧
      (∀ x, Q.core.labelDomains x = []) ∧
      (∀ u, Q.core.useDomains u = []) ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      Q.data.uniform_forward_anchors.growthBound = X.growthBound ∧
      HEq Q.data.planned_response (suppliedFreePlannedResponse X)) ∧
      Q.growthBound = X.growthBound ∧ Q.growthJetOrder = X.growthJetOrder ∧
      Q.growthSideWeight = X.growthSideWeight ∧
      ∃ W : PacketRegimeWitness X.core, HEq Q.data (suppliedFreePacketDataOf X W) := by
  let Y := X.toFlagRawJet.toAtlas X.nodes_pos
  obtain ⟨W⟩ := Y.nonempty_regime
  let D := X.suppliedFreePacketDataOf W
  have metadata := X.suppliedFreePacketDataOf_chartMetadata W
  have retained := X.suppliedFreePacketDataOf_sourceRetention W
  obtain ⟨hD, hgrowth, hrooms, hresponse, hkeeps, hstates⟩ := metadata
  change D.plan = X.plan at hD
  exact ⟨{ core := X.core
           data := D
           cutoff_values := X.cutoff_values
           cutoff_tags := X.cutoff_tags
           chart_domain := Y.chart_domain
           scale_identity := Y.scale_identity
           background_identity := Y.background_identity
           reference_covered := Y.reference_covered
           actual_jet := Y.actual_jet
           regular := flagChartRegular E
           comparisons := by rw [hD]; exact X.plan_comparisons
           states := by
             intro h
             obtain ⟨hbg, hrooms, R₀, hR₀⟩ := hstates h
             exact ⟨hbg, hrooms, R₀, by simpa only [hD] using hR₀⟩
           logarithm_frame := rfl
           backgroundAtlas_frame := rfl
           realLift_frame := rfl
           ordinaryDomain_frame := rfl
           freeDomain_frame := rfl
           coverageBox := X.coverageBox
           coverageBox_open := X.coverageBox_open
           coverageBox_germ := X.coverageBox_germ
           plan_coverageBox := by
             rw [hD]
             exact X.plan_coverageBox
           family_coverage := by
             rw [hD]
             exact X.family_coverage
           coverage := by
             rw [hD]
             exact X.coverage
           coverage_chart := X.coverage_chart
           plan_keeps := by
             rw [hD]
             exact X.plan_keeps
           plan_fits := by
             rw [hD]
             exact X.plan_fits
           plan_items := by
             rw [hD]
             exact X.plan_items
           plan_held := by
             rw [hD]
             exact X.plan_held
           plan_joinControls := by
             rw [hD]
             intro R
             have hl := X.plan_later R R ⟨PacketRequest.refines_refl R, fun _ _ => le_rfl,
               fun _ hp => hp, le_rfl, le_rfl, fun _ hr hn => absurd hr hn, fun _ ht _ => ht⟩
             exact ⟨X.plan_joins R, fun j hj => le_antisymm ((X.plan R).refines.2.2.2.2.2.1 j)
               (hl.2.1 j hj), hl.2.2.2.2.2.1⟩
           planned_keeps := hkeeps
           growthBound := X.growthBound
           growthBound_sameShape := X.growthBound_sameShape
           chart_bounds := by
             rw [hD]
             exact X.chart_bounds
           growthJetOrder := X.growthJetOrder
           growthJetOrder_le_plan := by
             rw [hD]
             exact X.plan_growthJetOrder
           growthSideWeight := X.growthSideWeight
           growthSideWeight_le_plan := by
             rw [hD]
             exact X.plan_growthSideWeight
           columnStructure := by
             rw [hD]
             exact X.columnStructure
           growth := fun R ι Tf Ev L hq hw _ hrooms hbg hL =>
             X.growth R ι Tf Ev L hq hw hrooms hbg hL }, ⟨rfl, heq_of_eq hD, hrooms, X.tree_array, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    retained.1, retained.2, hgrowth, hresponse⟩, rfl, rfl, rfl, W, HEq.rfl⟩

/-- The same concrete construction retains both source laws, the original
response and the growth constants before its witness is selected. Starts
for smaller rooms may depend on the individual member.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,90–158. -/
theorem exists_chartFramePacket_with_core_and_sourceRetention (X : ChartDispersal A word array E) :
    ∃ Q : ChartFramePacket A word E X.freeDomain,
      Q.core = X.core ∧ HEq Q.data.plan X.plan ∧
      HEq Q.data.familyRooms (fun (R : PacketRequest m n k b) (ι : Type)
        (A : ControlledPacketTests F b (X.plan R).working ι) =>
        ∀ i, ChartTestRooms E (A.test i)) ∧ Q.core.tree.array = array ∧
      (∀ t, Q.core.transitionDomains t = []) ∧
      (∀ x, Q.core.labelDomains x = []) ∧
      (∀ u, Q.core.useDomains u = []) ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      Q.data.uniform_forward_anchors.growthBound = X.growthBound ∧
      HEq Q.data.planned_response (suppliedFreePlannedResponse X) := by
  obtain ⟨Q, retained, _⟩ := X.exists_chartFramePacket_with_completeSourceRetention
  exact ⟨Q, retained⟩

/-- A chart dispersal produces a chart-frame packet with its exact concrete
core and plan, retaining the original array and empty item-domain lists.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
theorem exists_chartFramePacket_with_core (X : ChartDispersal A word array E) :
    ∃ Q : ChartFramePacket A word E X.freeDomain,
      Q.core = X.core ∧ HEq Q.data.plan X.plan ∧
      HEq Q.data.familyRooms (fun (R : PacketRequest m n k b) (ι : Type)
        (A : ControlledPacketTests F b (X.plan R).working ι) =>
        ∀ i, ChartTestRooms E (A.test i)) ∧ Q.core.tree.array = array ∧
      (∀ t, Q.core.transitionDomains t = []) ∧
      (∀ x, Q.core.labelDomains x = []) ∧
      (∀ u, Q.core.useDomains u = []) := by
  obtain ⟨Q, hcore, hplan, hrooms, harray, htrans, hlabels, huses, _⟩ :=
    X.exists_chartFramePacket_with_core_and_sourceRetention
  exact ⟨Q, hcore, hplan, hrooms, harray, htrans, hlabels, huses⟩

/-- Fitting both ordinary rooms to the smaller chart leaves the finite
items, words and entering prefixes at a held join unchanged.
Source: `03-separation.tex:132–147,191–205`, `04-calculus.tex:46–77,141–158`. -/
theorem restrictPlan_held (X : ChartDispersal A word array E)
    {E' : FlagChartExtension C} (S : X.toFlagRawJet.ChartShrink E') :
    PreparationKeepsHeld (S.jet.toCore X.nodes_pos) (fun R => (X.restrictPlan S R).working) := by
  intro L R zeros kept
  have listed : ListsFixedZeros X.core (E'.fitChartRequest L) :=
    ⟨zeros.1, (zeros.of_core X.core).2⟩
  have fitted : HeldDemandsKept (E'.fitChartRequest L) (E'.fitChartRequest R) :=
    ⟨kept.words, ⟨kept.items.labels, kept.items.uses, kept.items.normalizations,
      kept.items.transitions, kept.items.earlierTransitions⟩, kept.entries⟩
  exact X.plan_held listed fitted

#print axioms restrictPlan_held

/-- Restricting a chart dispersal retains its exact raw lifted functions
while restricting its free room. In particular their representative and tag
semantics can be transported to the selected restricted dispersal.
Source: `04-calculus.tex:90–158`; `03-separation.tex:62–205`. -/
theorem exists_restrict_with_raw (X : ChartDispersal A word array E)
    {E' : FlagChartExtension C} (hE' : E'.Inside E) {V : Set (Space k)} (hVopen : IsOpen V)
    (hV : V ⊆ X.freeDomain)
    (hVref : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) :
    ∃ Y : ChartDispersal A word array E',
      Y.freeDomain = V ∧ Y.toFlagRawJet.raw = X.toFlagRawJet.raw := by
  classical
  let S : X.toFlagRawJet.ChartShrink E' :=
    { inside := hE'
      free := V
      free_open := hVopen
      free_subset := hV
      free_reference := hVref }
  have hm := X.nodes_pos
  refine ⟨{
    toFlagRawJet := S.jet
    nodes_pos := X.nodes_pos
    cutoff_values := X.cutoff_values
    cutoff_tags := X.cutoff_tags
    coverageBox := X.coverageBox ∩ E'.domain
    coverageBox_open := X.coverageBox_open.inter E'.domain_open
    coverageBox_germ := ⟨X.coverageBox_germ,
      E'.ball_domain b (Metric.mem_ball_self E'.radius_positive)⟩
    plan := X.restrictPlan S
    plan_joins := fun R => X.plan_joins (E'.fitChartRequest R)
    ordinary_room := fun R t ht =>
      complexify_mem_ball.mp (X.restrictPlan_larger S R ht).2.1
    ordinary_chart := fun R => (X.restrictPlan_larger S R).trans inter_subset_left
    ordinary_chart_closure := fun R =>
      (closure_mono (X.restrictPlan_larger S R)).trans E'.closure_chartRoomSet
    plan_coverageBox := fun R x hx =>
      ⟨X.plan_coverageBox (E'.fitChartRequest R) hx, (X.restrictPlan_larger S R hx).1⟩
    coherenceOrder := 0
    coherence := packetCoherence_of_injective_lift _ (fun _ _ h => h) _
    plan_comparisons := fun R => X.plan_comparisons (E'.fitChartRequest R)
    plan_later := fun O R h => X.plan_later O (E'.fitChartRequest R) (E'.later_fitChartRequest h)
    plan_keeps := by
      intro R₀ R' hlater hsub hfits
      have hR' : E'.fitChartRequest R' = R' :=
        E'.fitChartRequest_of_subset (hsub.trans (X.restrictPlan_larger S R₀))
      change (X.plan (E'.fitChartRequest R')).working.ordinary = R'.ordinary
      rw [hR']
      exact X.plan_keeps (E'.fitChartRequest R₀) R' hlater hsub hfits
    plan_fits := by
      intro R₀ R' hlater hsub hfits
      have hR' : E'.fitChartRequest R' = R' :=
        E'.fitChartRequest_of_subset (hsub.trans (X.restrictPlan_larger S R₀))
      change OrdinaryRoomFits X.core ((X.plan (E'.fitChartRequest R₀)).working.withRoom R'.ordinary)
        (X.plan (E'.fitChartRequest R')).working
      rw [hR']
      exact X.plan_fits (E'.fitChartRequest R₀) R' hlater hsub hfits
    plan_items := fun R =>
      have items := X.plan_items (E'.fitChartRequest R)
      ⟨items.1, items.2.1, fun u used fresh terminal =>
        (items.2.2 u used fresh terminal).imp (fun fixed L => fixed (E'.fitChartRequest L)) id⟩
    plan_held := X.restrictPlan_held S
    growthBound := X.growthBound
    growthBound_sameShape := X.growthBound_sameShape
    planned := by
      intro R ι T hT hrooms Ev
      have hroom : ∀ i sign j, ((T.test i).geometry.room sign j).domain ⊆
          chartPreimage (T.test i) E'.domain := fun i => S.room_subset_of_flag hm (Ev i)
      obtain ⟨resp, htr, hbg, hgr, hkeep⟩ := X.planned (E'.fitChartRequest R) ι T hT
        (fun i => FlagRawJet.ChartShrink.chartTestRooms_old hE' (hroom i) (hrooms i))
        (fun i => S.flagToOld hm (Ev i))
      have hroom' : ∀ i sign j, ((resp.family.test i).geometry.room sign j).domain ⊆
          chartPreimage (resp.family.test i) E'.domain := by
        intro i sign j z hz
        have h1 := hroom i sign j (resp.domain_subset i sign j hz)
        refine ⟨((resp.family.test i).room_ordinary_range hz).1, ?_⟩
        have hv := (resp.same_inputs i).2.2.2.2.2
        change (resp.family.test i).ordinary.value z ∈ E'.domain
        rw [← hv]
        exact h1.2
      exact ⟨{ family := resp.family
               evaluation := fun i => S.toNew hm (resp.evaluation i) (hroom' i)
               bounds := S.toDifferentiatedBounds hm hroom' resp.bounds
               same_inputs := resp.same_inputs
               domain_subset := resp.domain_subset
               side_weight := resp.side_weight
               side_power := resp.side_power
               epsilon := resp.epsilon
               contours := resp.contours
               side_defining := resp.side_defining
               cutoff_overlap := resp.cutoff_overlap
               seed_coverage := fun i z hw =>
                 ⟨(resp.seed_coverage i z hw).1, fun v hv l hb ho hz =>
                   ⟨(resp.seed_coverage i z hw).2 v hv l hb ho hz,
                     hroom' i _ _ ((resp.family.test i).ownerRegion_subset_domain _ _ _ hz)⟩⟩
               threshold := resp.threshold
               threshold_expressions := resp.threshold_expressions
               retained_threshold_expressions := resp.retained_threshold_expressions
               family_threshold_expressions := resp.family_threshold_expressions
               family_ready := resp.family_ready
               family_logarithm := resp.family_logarithm
               full_forward_ray := resp.full_forward_ray
               lifts := resp.lifts }, htr, hbg,
        fun L hL => S.labelGrowth_toNew hm hroom' (hgr L
          ⟨packetRequest_refines_trans hL.refines (E'.refines_fitChartRequest R), hL.retainedJoins,
            hL.derivatives, hL.maximumJoinEpsilon, hL.normalizations, hL.jetOrder,
            hL.taylorOrder, hL.backstep, hL.angularBufferPowers, hL.safeIntervalLength,
            hL.collarWindowConstant⟩), hkeep⟩
    chart_bounds := by
      intro R ι T hT hrooms Ev hcb
      have hroom := fun i => (hcb i).1
      obtain ⟨Ev', ⟨B⟩, hlift, hcb'⟩ := X.chart_bounds (E'.fitChartRequest R) ι T hT
        (fun i => FlagRawJet.ChartShrink.chartTestRooms_old hE' (hroom i) (hrooms i))
        (fun i => S.toOld hm (Ev i)) (fun i => S.chartBackground_toOld hm (hcb i))
      exact ⟨fun i => S.toNew hm (Ev' i) (hroom i), ⟨S.toDifferentiatedBounds hm hroom B⟩, hlift,
        fun i => S.chartBackground_toNew hm (hroom i) (hcb' i)⟩
    columnStructure := by
      intro R O hO ι T hT hrooms Ev hcb
      have hroom := fun i => (hcb i).1
      have hcert := X.columnStructure (E'.fitChartRequest R) O hO ι T hT
        (fun i => FlagRawJet.ChartShrink.chartTestRooms_old hE'
          (fun sign j _ hz => hroom i sign j ((T.test i).mem_weaken_domain_of_backstep
            (PacketRequest.frameOverlay_refines_right hO) rfl hz)) (hrooms i))
        (fun i => S.toOld hm (Ev i)) (fun i => S.chartBackground_toOld hm (hcb i))
      rcases hcert with ⟨Ev', hlift, hgood, D, hcross, hcut, hsafe⟩ | ⟨σ, hσ, Sw, h⟩
      · exact Or.inl ⟨fun i => S.toNew hm (Ev' i) (hroom i), hlift,
          fun i => S.chartBackground_toNew hm (hroom i) (hgood i),
          S.toDifferentiatedBounds hm hroom D, S.numericalCrossControl_toNew hm hroom hcross,
          (fun s => (S.ofIndex_joinIndex hm hroom s).trans (hcut (S.ofIndex hm hroom s))),
          fun i u hu hr => S.safeColumn_toNew hm hroom (hsafe i u hu hr)⟩
      · refine Or.inr ⟨σ, hσ, Sw, fun δ hδ hδ' => ?_⟩
        obtain ⟨Ev', hlift, hgood, D, hcross, hcut, hsafe⟩ := h δ hδ hδ'
        exact ⟨fun i => S.toNew hm (Ev' i) (hroom i), hlift,
          fun i => S.chartBackground_toNew hm (hroom i) (hgood i),
          S.toDifferentiatedBounds hm hroom D, S.numericalCrossControl_toNew hm hroom hcross,
          (fun s => (S.ofIndex_joinIndex hm hroom s).trans (hcut (S.ofIndex hm hroom s))),
          fun i u hu hr hs => S.safeColumn_toNew hm hroom (hsafe i u hu hr hs)⟩
    growthJetOrder := X.growthJetOrder
    plan_growthJetOrder := fun R => X.plan_growthJetOrder (E'.fitChartRequest R)
    growthSideWeight := X.growthSideWeight
    plan_growthSideWeight := fun R => X.plan_growthSideWeight (E'.fitChartRequest R)
    growth := by
      intro R ι Tf Ev L hq hw hrooms hcb hL covered
      exact S.labelGrowth_ofOld hm hcb (X.growth R ι Tf (fun i => S.toOld hm (Ev i)) L hq hw
        (fun i => FlagRawJet.ChartShrink.chartTestRooms_old hE' (hcb i).1 (hrooms i))
        (fun i => S.chartBackground_toOld hm (hcb i)) hL covered)
    family_coverage := by
      intro R ι Tf hrooms
      obtain ⟨H, hH, hcov⟩ := X.family_coverage (E'.fitChartRequest R) Tf
        (fun i => FlagRawJet.ChartShrink.chartTestRooms_old hE'
          (X.restrictPlan_rooms S R (Tf.test i)) (hrooms i))
      exact ⟨H, hH, hcov⟩
    coverage := by
      intro R M p ε
      obtain ⟨H, hH, hcov⟩ := X.coverage (E'.fitChartRequest R) M p ε
      refine ⟨H, hH, fun T hcontrol hrooms => ?_⟩
      exact hcov T
        (Hilbert16.MixedLayers.PacketTestControls.change_background inter_subset_left
          (fun x hx => hE'.2.2 x hx.2) hcontrol)
        (FlagRawJet.ChartShrink.chartTestRooms_old hE' (X.restrictPlan_rooms S R T) hrooms)
    coverage_chart := by
      obtain ⟨B, hB, hbB, p, hcov⟩ := X.coverage_chart
      refine ⟨B ∩ E'.domain, hB.inter E'.domain_open,
        ⟨hbB, E'.ball_domain b (Metric.mem_ball_self E'.radius_positive)⟩, p, fun R => ?_⟩
      obtain ⟨w, hw⟩ := hcov R
      refine ⟨w, ?_⟩
      intro O hO hfit R' hl hu hd hp ι Tf hrooms hpre hside
      exact hw O (hO.trans inter_subset_left) hfit R' hl hu hd hp Tf
        (fun i => FlagRawJet.ChartShrink.chartTestRooms_old hE'
          (fun sign j z hz => ⟨(hpre i sign j hz).1, (hO (hpre i sign j hz).2).2⟩) (hrooms i))
        hpre hside }, rfl, rfl⟩

/-- A concrete chart dispersal whose raw domains admit every prescribed tag
retains that property on the actual packet selected in a smaller chart and
free room. The packet also retains its original array and empty item lists.
Source: `04-calculus.tex:90–158`; `03-separation.tex:62–205`. -/
theorem exists_chartFramePacket_inside_with_raw_retag
    (X : ChartDispersal A word array E)
    (hretag : ∀ sign α (r : (X.toFlagRawJet.raw sign α).Representative)
      (t : FlagLift F) x, x ∈ (X.toFlagRawJet.raw sign α).domain r →
        ∃ s, (X.toFlagRawJet.raw sign α).tag s = t ∧
          x ∈ (X.toFlagRawJet.raw sign α).domain s)
    {E' : FlagChartExtension C} (hE' : E'.Inside E)
    {V : Set (Space k)} (hVopen : IsOpen V) (hV : V ⊆ X.freeDomain)
    (hVref : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) :
    ∃ Q : ChartFramePacket A word E' V,
      Q.core.tree.array = array ∧
      (∀ t, Q.core.transitionDomains t = []) ∧
      (∀ x, Q.core.labelDomains x = []) ∧
      (∀ u, Q.core.useDomains u = []) ∧
      ∀ sign α (r : (Q.core.raw sign α).Representative) (t : FlagLift F) x,
        x ∈ (Q.core.raw sign α).domain r →
          ∃ s, (Q.core.raw sign α).tag s = t ∧ x ∈ (Q.core.raw sign α).domain s := by
  obtain ⟨Y, hY, hraw⟩ := exists_restrict_with_raw X hE' hVopen hV hVref
  obtain ⟨Q, hQ, _, _, harray, htransitions, hlabels, huses⟩ :=
    exists_chartFramePacket_with_core Y
  rw [← hY]
  refine ⟨Q, harray, htransitions, hlabels, huses, ?_⟩
  rw [hQ]
  change ∀ sign α (r : (Y.toFlagRawJet.raw sign α).Representative)
    (t : FlagLift F) x, x ∈ (Y.toFlagRawJet.raw sign α).domain r →
      ∃ s, (Y.toFlagRawJet.raw sign α).tag s = t ∧
        x ∈ (Y.toFlagRawJet.raw sign α).domain s
  rw [hraw]
  exact hretag

end Hilbert16.OneRateLayers.ChartDispersal
