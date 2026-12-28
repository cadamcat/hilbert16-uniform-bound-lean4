import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.NumericalControl
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Pending.ComplexifyBall
import Hilbert16.OneRateLayers.Pending.LiftCoherence
import Hilbert16.OneRateLayers.Pending.RefinesTrans
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.RawPackets.ChartCohortResponses
import Hilbert16.RawPackets.ChartCohortRestriction
import Hilbert16.RawPackets.ChartFrameProvenance
/-! # Concrete chart factories with common-threshold response sources

The restricted dispersal and chart-frame packet keep their exact raw jet,
plan, growth bound and estimate floors before any existential projection.
Source: `03-separation.tex:62–112`; `04-calculus.tex:90–158`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.OneRateLayers.ChartDispersal
open Set Filter Hilbert16.Blueprint Hilbert16.RawPackets
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C}

/-- The same explicit restricted dispersal retains its jet, plan, growth
bound, estimate floors and common-threshold response capability together.
Source: `03-separation.tex:62–112`; `04-calculus.tex:90–158`. -/
theorem exists_restrict_with_cohortSource
    (X : ChartDispersal A word array E) (S : X.toFlagRawJet.ChartShrink E')
    (hsource : ChartCohortPlannedResponses X.toFlagRawJet X.nodes_pos X.plan X.growthBound) :
    ∃ Y : ChartDispersal A word array E',
      Y.freeDomain = S.free ∧ Y.toFlagRawJet = S.jet ∧
      HEq Y.plan (X.restrictPlan S) ∧ Y.growthBound = X.growthBound ∧
      Y.growthJetOrder = X.growthJetOrder ∧ Y.growthSideWeight = X.growthSideWeight ∧
      ChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound := by
  classical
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
        (fun i => FlagRawJet.ChartShrink.chartTestRooms_old S.inside (hroom i) (hrooms i))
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
        (fun i => FlagRawJet.ChartShrink.chartTestRooms_old S.inside (hroom i) (hrooms i))
        (fun i => S.toOld hm (Ev i)) (fun i => S.chartBackground_toOld hm (hcb i))
      exact ⟨fun i => S.toNew hm (Ev' i) (hroom i), ⟨S.toDifferentiatedBounds hm hroom B⟩, hlift,
        fun i => S.chartBackground_toNew hm (hroom i) (hcb' i)⟩
    columnStructure := by
      intro R O hO ι T hT hrooms Ev hcb
      have hroom := fun i => (hcb i).1
      have hcert := X.columnStructure (E'.fitChartRequest R) O hO ι T hT
        (fun i => FlagRawJet.ChartShrink.chartTestRooms_old S.inside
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
        (fun i => FlagRawJet.ChartShrink.chartTestRooms_old S.inside (hcb i).1 (hrooms i))
        (fun i => S.chartBackground_toOld hm (hcb i)) hL covered)
    family_coverage := by
      intro R ι Tf hrooms
      obtain ⟨H, hH, hcov⟩ := X.family_coverage (E'.fitChartRequest R) Tf
        (fun i => FlagRawJet.ChartShrink.chartTestRooms_old S.inside
          (X.restrictPlan_rooms S R (Tf.test i)) (hrooms i))
      exact ⟨H, hH, hcov⟩
    coverage := by
      intro R M p ε
      obtain ⟨H, hH, hcov⟩ := X.coverage (E'.fitChartRequest R) M p ε
      refine ⟨H, hH, fun T hcontrol hrooms => ?_⟩
      exact hcov T
        (Hilbert16.MixedLayers.PacketTestControls.change_background inter_subset_left
          (fun x hx => S.inside.2.2 x hx.2) hcontrol)
        (FlagRawJet.ChartShrink.chartTestRooms_old S.inside (X.restrictPlan_rooms S R T) hrooms)
    coverage_chart := by
      obtain ⟨B, hB, hbB, p, hcov⟩ := X.coverage_chart
      refine ⟨B ∩ E'.domain, hB.inter E'.domain_open,
        ⟨hbB, E'.ball_domain b (Metric.mem_ball_self E'.radius_positive)⟩, p, fun R => ?_⟩
      obtain ⟨w, hw⟩ := hcov R
      refine ⟨w, ?_⟩
      intro O hO hfit R' hl hu hd hp ι Tf hrooms hpre hside
      exact hw O (hO.trans inter_subset_left) hfit R' hl hu hd hp Tf
        (fun i => FlagRawJet.ChartShrink.chartTestRooms_old S.inside
          (fun sign j z hz => ⟨(hpre i sign j hz).1, (hO (hpre i sign j hz).2).2⟩) (hrooms i))
        hpre hside }, rfl, rfl, HEq.rfl, rfl, rfl, rfl,
    X.cohortPlannedResponses_restrict S hsource⟩

/-- The same concrete construction retains both source laws, the original
response and the growth constants before its witness is selected. Starts
for smaller rooms may depend on the individual member.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,90–158. -/
theorem exists_chartFramePacket_with_growthSource_and_completeSourceRetention (X : ChartDispersal A word array E) :
    ∃ Q : ChartFramePacket A word E X.freeDomain,
      Q.core = X.core ∧ HEq Q.data.plan X.plan ∧
      HEq Q.data.familyRooms (fun (R : PacketRequest m n k b) (ι : Type)
        (T : ControlledPacketTests F b (X.plan R).working ι) =>
        ∀ i, ChartTestRooms E (T.test i)) ∧ Q.core.tree.array = array ∧
      (∀ t, Q.core.transitionDomains t = []) ∧
      (∀ x, Q.core.labelDomains x = []) ∧
      (∀ u, Q.core.useDomains u = []) ∧ Q.growthBound = X.growthBound ∧
      Q.growthJetOrder = X.growthJetOrder ∧ Q.growthSideWeight = X.growthSideWeight ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      Q.data.uniform_forward_anchors.growthBound = X.growthBound ∧
      HEq Q.data.planned_response (suppliedFreePlannedResponse X) ∧
      ∃ W : PacketRegimeWitness X.core, HEq Q.data (suppliedFreePacketDataOf X W) := by
  obtain ⟨Q, ⟨hcore, hplan, hrooms, harray, htrans, hlabels, huses,
      hstarts, hrebase, hdataGrowth, hresponse⟩, hgrowth, hjet, hside, W, hdata⟩ :=
    X.exists_chartFramePacket_with_completeSourceRetention
  exact ⟨Q, hcore, hplan, hrooms, harray, htrans, hlabels, huses,
    hgrowth, hjet, hside, hstarts, hrebase, hdataGrowth, hresponse, W, hdata⟩

/-- The same concrete construction retains both source laws, the original
response and the growth constants before its witness is selected. Starts
for smaller rooms may depend on the individual member.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,90–158. -/
theorem exists_chartFramePacket_with_growthSource_and_sourceRetention (X : ChartDispersal A word array E) :
    ∃ Q : ChartFramePacket A word E X.freeDomain,
      Q.core = X.core ∧ HEq Q.data.plan X.plan ∧
      HEq Q.data.familyRooms (fun (R : PacketRequest m n k b) (ι : Type)
        (T : ControlledPacketTests F b (X.plan R).working ι) =>
        ∀ i, ChartTestRooms E (T.test i)) ∧ Q.core.tree.array = array ∧
      (∀ t, Q.core.transitionDomains t = []) ∧
      (∀ x, Q.core.labelDomains x = []) ∧
      (∀ u, Q.core.useDomains u = []) ∧ Q.growthBound = X.growthBound ∧
      Q.growthJetOrder = X.growthJetOrder ∧ Q.growthSideWeight = X.growthSideWeight ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      Q.data.uniform_forward_anchors.growthBound = X.growthBound ∧
      HEq Q.data.planned_response (suppliedFreePlannedResponse X) := by
  obtain ⟨Q, hcore, hplan, hrooms, harray, htrans, hlabels, huses,
      hgrowth, hjet, hside, hstarts, hrebase, hdataGrowth, hresponse, _⟩ :=
    X.exists_chartFramePacket_with_growthSource_and_completeSourceRetention
  exact ⟨Q, hcore, hplan, hrooms, harray, htrans, hlabels, huses,
    hgrowth, hjet, hside, hstarts, hrebase, hdataGrowth, hresponse⟩

/-- The actual chart-frame packet retains the dispersal's exact core and
plan, literal family-room predicate, growth function and estimate floors.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
theorem exists_chartFramePacket_with_growthSource (X : ChartDispersal A word array E) :
    ∃ Q : ChartFramePacket A word E X.freeDomain,
      Q.core = X.core ∧ HEq Q.data.plan X.plan ∧
      HEq Q.data.familyRooms (fun (R : PacketRequest m n k b) (ι : Type)
        (T : ControlledPacketTests F b (X.plan R).working ι) =>
        ∀ i, ChartTestRooms E (T.test i)) ∧ Q.core.tree.array = array ∧
      (∀ t, Q.core.transitionDomains t = []) ∧
      (∀ x, Q.core.labelDomains x = []) ∧
      (∀ u, Q.core.useDomains u = []) ∧ Q.growthBound = X.growthBound ∧
      Q.growthJetOrder = X.growthJetOrder ∧ Q.growthSideWeight = X.growthSideWeight := by
  obtain ⟨Q, hcore, hplan, hrooms, harray, htrans, hlabels, huses, hgrowth, hjet, hside, _⟩ :=
    X.exists_chartFramePacket_with_growthSource_and_sourceRetention
  exact ⟨Q, hcore, hplan, hrooms, harray, htrans, hlabels, huses, hgrowth, hjet, hside⟩

end Hilbert16.OneRateLayers.ChartDispersal
