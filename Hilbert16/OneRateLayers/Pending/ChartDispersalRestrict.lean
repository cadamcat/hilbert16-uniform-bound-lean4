import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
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
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.NumericalControl
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Pending.ComplexifyBall
import Hilbert16.OneRateLayers.Pending.LiftCoherence
import Hilbert16.OneRateLayers.Pending.RefinesTrans
import Hilbert16.OneRateLayers.PlanRoom
/-!
# Restriction of a chart dispersal to a smaller chart frame
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/- Proof. Keep the raw atlas and the cutoffs literally (`FlagRawJet.ChartShrink.jet`). Plan a
request by the old plan of the request with its room fitted into the holomorphic domain and the
ball of `E'` (`ChartDispersal.restrictPlan`; the room is kept when it already lies there, which gives
`plan_keeps` and `plan_fits` from the old ones), so the controlled families of the new plans are
those of the old plans. The two packet cores differ only in their chart logarithms and background
packets, which agree on the ordinary preimage of `E'.domain` (`hE'.2.2`), where every room of a
test evaluated by the new core lies; so evaluations, formula evaluations, source terms,
differentiated bounds, their cross control, safe columns and label growth move between the cores
with the same jets (`ChartDispersalRestrict/Transport.lean`), and `planned`, `chart_bounds`,
`columnStructure`, `growth`, `coverage` and `coverage_chart` follow from the old fields. -/
/-- A chart dispersal restricts to every chart extension inside its own and every open free
domain inside its own that contains a tail of the free reference inputs, with the same array.
Source: `04-calculus.tex:90–158`; `03-separation.tex:62–205`; `11-counting.tex:838–871`. -/
theorem ChartDispersal.exists_restrict (X : ChartDispersal A word array E)
    {E' : FlagChartExtension C} (hE' : E'.Inside E) {V : Set (Space k)} (hVopen : IsOpen V)
    (hV : V ⊆ X.freeDomain)
    (hVref : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) :
    ∃ Y : ChartDispersal A word array E', Y.freeDomain = V := by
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
    plan_held := by
      intro L R zeros kept
      have listed : ListsFixedZeros X.core (E'.fitChartRequest L) :=
        ⟨(zeros.of_core X.core).1, (zeros.of_core X.core).2⟩
      have fitted : HeldDemandsKept (E'.fitChartRequest L) (E'.fitChartRequest R) :=
        ⟨kept.words, ⟨kept.items.labels, kept.items.uses, kept.items.normalizations,
          kept.items.transitions, kept.items.earlierTransitions⟩, kept.entries⟩
      exact X.plan_held listed fitted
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
      have hroomT : ∀ i sign j, ((T.test i).geometry.room sign j).domain ⊆
          chartPreimage (T.test i) E'.domain := fun i sign j z hz =>
        hroom i sign j (by
          change z ∈ (((T.test i).weaken (PacketRequest.frameOverlay_refines_right hO)).geometry.room sign j).domain
          rw [(T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hO) rfl]
          exact hz)
      have hcert := X.columnStructure (E'.fitChartRequest R) O hO ι T hT
        (fun i => FlagRawJet.ChartShrink.chartTestRooms_old hE' (hroomT i) (hrooms i))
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
        hpre hside }, rfl⟩

end Hilbert16.OneRateLayers
