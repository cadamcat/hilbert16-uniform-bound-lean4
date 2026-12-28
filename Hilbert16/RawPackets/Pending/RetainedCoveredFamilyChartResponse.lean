import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ControlledPacketStartRestriction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartCoveredStartRestriction
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.RefinesTrans
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.AngularAnchor
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.CoverageCut
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.RawEvaluation
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.Restriction
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ChartRawCoveredRestriction
set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}


/-- The concrete response keeps the complete start restriction on the same
family. A common coverage threshold on the supplied family is fixed before the
response makes its room restriction. All member coverage and readiness at
that same threshold survive together with the planned bounds and chart
re-evaluation; coverage on other families is not required.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–60,90–158`. -/
theorem chartResponse_of_covered_family_with_startRestrictions (J : FlagRawJet A word array E) (hm : 0 < m)
    {β : Type} (member : β → PacketCore (FlagLift F) F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R) (g : PacketRequest m n k b → ℝ)
    (q : ℕ) (hq : ∀ R, q ≤ (plan R).working.jetOrder)
    (w : ℝ) (hw : ∀ R, w ≤ (plan R).working.minimumSideWeight)
    (hchart : ∀ R, (plan R).working.ordinary.larger ⊆ E.domain)
    (hbg : ∀ R, ∃ M : ℝ, ∀ l, ∀ w ∈ (plan R).working.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ (plan R).working.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (hraw : ∀ (R : PacketRequest m n k b) {ι : Type} (T : ControlledPacketTests F b (plan R).working ι),
      T.Covers (plan R).comparisons → (∀ i, ChartTestRooms E (T.test i)) →
      ∀ seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i),
        (∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i)) →
        PacketFamilyCoverage T seed →
        ∃ B : RawPacketBounds T E', ∀ t ht, (B.transition t ht).truncation = (plan R).truncation t ht)
    (hgrowth : FamilyLabelGrowthFrom J hm q w g)
    (hcut : ∀ c r, (J.cutoff c).domain r = {x | complexOrdinaryPart x ∈ E.domain})
    (hrep : ∀ c (t : FlagLift F), ∃ r, (J.cutoff c).tag r = t)
    (hval : ∀ c r s, (J.cutoff c).value r = (J.cutoff c).value s)
    (hrawtag : ∀ sign α (r : (J.raw sign α).Representative) (t : FlagLift F) x,
      x ∈ (J.raw sign α).domain r →
        ∃ s, (J.raw sign α).tag s = t ∧ x ∈ (J.raw sign α).domain s)
    (hbtpos : ∀ R l sign j t ht matchAt,
      0 < ((plan R).backgroundTruncation l sign j t ht matchAt).cutoff) :
    ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (plan R).working ι),
      T.Covers (plan R).comparisons → (∀ i, ChartTestRooms E (T.test i)) →
      ∀ seed : ∀ i, PacketFlagEvaluation (J.toCore hm) (T.test i),
      ∀ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) →
        (∀ i, ChartCovered J (T.test i) H) →
        (∀ c i, ChartRawCovered (member c).toPacketAtlas (T.test i) H) →
      ∃ response : FlagPacketResponse T seed,
        ∃ (start anchor : ι → ℝ),
          (∀ i, PacketTestStartRestriction (T.test i) (response.family.test i)
            (start i) (anchor i)) ∧
        response.CoversSeedWindow ∧
        (∀ t ht, (response.bounds.transition t ht).truncation = (plan R).truncation t ht) ∧
        (∀ l sign j t ht matchAt,
          (response.bounds.background_transition l sign j t ht matchAt).truncation =
            (plan R).backgroundTruncation l sign j t ht matchAt) ∧
        (∀ L : PacketRequest m n k b, L.GrowthExtension R →
          PacketLabelGrowth response.family response.evaluation L (g L)) ∧
        (∀ i, ChartTestRooms E (response.family.test i)) ∧
        (∃ seed₀ : ∀ i, PacketEvaluation (J.toCore hm) (response.family.test i),
          ∀ i, ChartReevaluation J hm (response.family.test i)
            (seed₀ i) (response.evaluation i)) ∧
        (∀ c i, ChartRawCovered (member c).toPacketAtlas (response.family.test i) H) ∧
          (∀ i sign j z, z ∈ ((response.family.test i).geometry.room sign j).domain →
            H.Ready (response.family.test i).path z.re) ∧
          response.KeepsJoins := by
  classical
  intro R ι T hT hrooms seed H hH hcover hmembercov
  have cuts := fun i => PlannedFrom.coverage_cut (T.test i) H hH
  let s : ι → ℝ := fun i => Classical.choose (cuts i)
  have hs := fun i => Classical.choose_spec (cuts i)
  choose anchor later after keeps using fun i =>
    PlannedFrom.coverage_anchor (T.test i) (J.toCore hm).firstBand H hH (s i) (hs i).1 (hs i).2.2
  obtain ⟨Q⟩ := controlledPacket_startRestriction_exists T s anchor
    (fun i => (hs i).1) later after
  have hnewrooms : ∀ i, ChartTestRooms E (Q.family.test i) := fun i =>
    PlannedFrom.restriction_chartRooms (Q.tests i) (hs i).1 (hrooms i)
  have hcovered : ∀ i, ChartCovered J (Q.family.test i) H := fun i =>
    ChartCovered.of_startRestriction (Q.tests i) (later i) (hcover i)
  have hready : ∀ i sign j z, z ∈ ((Q.family.test i).geometry.room sign j).domain →
      H.Ready (Q.family.test i).path z.re := by
    intro i sign j z hz
    rw [(Q.tests i).domains sign j] at hz
    simpa only [(Q.tests i).path] using (hs i).2.1 z.re hz.2
  let flag := fun i => PlannedFrom.restrictFlag (Q.tests i) (seed i)
  have hrawEval := fun i => PlannedFrom.rawEvaluation_exists_threshold J hm (Q.family.test i)
    (flag i) H (hcovered i) (hready i) (hchart R) hrawtag
  let Ev₀ := fun i => (flag i).extend (Classical.choose (hrawEval i))
  have hseed : ∀ i sign j z, z ∈ ((Q.family.test i).geometry.room sign j).domain →
      (Ev₀ i).coverageThreshold.Ready (Q.family.test i).path z.re := by
    intro i sign j z hz
    change (Classical.choose (hrawEval i)).coverageThreshold.Ready _ _
    rw [(Classical.choose_spec (hrawEval i)).1]
    exact hready i sign j z hz
  have hreeval := fun i => exists_chartReevaluation J hm (Q.family.test i) (Ev₀ i) hcut hrep hval
  let Ev := fun i => Classical.choose (hreeval i)
  have hEv : ∀ i, ChartReevaluation J hm (Q.family.test i) (Ev₀ i) (Ev i) :=
    fun i => Classical.choose_spec (hreeval i)
  have hQcovers : Q.family.Covers (plan R).comparisons := by
    simpa only [ControlledPacketTests.Covers, Q.threshold] using hT
  obtain ⟨B, hB⟩ := hraw R Q.family hQcovers hnewrooms Ev₀ Ev hEv
    (PacketFamilyCoverage.of_rooms (T := Q.family) (seed := Ev₀) hseed)
  obtain ⟨D, hD, hDB, _⟩ := exists_chartBounds_of_rawBounds J hm Q.family Ev₀ Ev hEv
    (hchart R) (hbg R) B (fun i z time => (Ev₀ i).coverAtOfRooms (hseed i) z time)
    (plan R).backgroundTruncation (hbtpos R)
    (plan R).backgroundTruncation_terms
  let response : FlagPacketResponse T seed := {
    family := Q.family
    evaluation := Ev
    bounds := D
    same_inputs := by
      intro i
      have hp := (Q.tests i).path
      have ho := (Q.tests i).ordinary
      exact ⟨(congrArg FreePath.freeLog hp).symm,
        (congrArg FreePath.referenceLog hp).symm,
        (congrArg FreePath.referenceBackground hp).symm,
        (congrArg FreePath.uncappedAnchor hp).symm,
        (congrArg FreePath.anchor hp).symm,
        (congrArg OrdinaryTest.value ho).symm⟩
    domain_subset := by
      intro i sign j
      rw [(Q.tests i).domains sign j]
      exact inter_subset_left
    side_weight := fun i => (Q.tests i).sideWeight
    side_power := fun i => (Q.tests i).sidePower
    epsilon := Hilbert16.Blueprint.responseAngles_of_eq fun i j => congrFun (Q.tests i).epsilon j
    contours := Hilbert16.Blueprint.responseContours_of_eq fun i sign j _ _ _ =>
      ⟨congrFun (Q.tests i |>.rooms sign j).2.1 _,
        congrFun (Q.tests i |>.rooms sign j).2.2.1 _⟩
    side_defining := fun i sign j z _ => congrFun (congrFun (congrFun
      (Q.tests i).sideDefining sign) j) z
    cutoff_overlap := by
      intro i c word z hz hzseed
      exact (hEv i).cutoff_overlap c word z hz hzseed
    threshold := PlannedFrom.margin H
    threshold_expressions := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
      rcases hH d hd with ⟨j, hj⟩ | ⟨i, j, hij, heq⟩
      · obtain ⟨t, ht, he⟩ := T.logarithm_comparisons j
        exact ⟨t, ht, hj.trans he.symm⟩
      · obtain ⟨t, ht, he⟩ := T.gap_comparisons i j hij
        exact ⟨t, ht, heq.trans he.symm⟩
    seed_coverage := by
      intro i z hwin
      have hreadyH : H.Ready (T.test i).path z.re := PlannedFrom.ready_of_margin hwin.2
      refine ⟨fun sign α hdem => ?_, fun v _ l _ _ hz => ?_⟩
      · have hdemT : (T.test i).MainDemandAt (plan R).working sign α z :=
          PacketTest.mainDemandAt_mono (Q.tests i).ownerRegion_subset hdem
        obtain ⟨r, -, hr⟩ := hcover i sign α z ⟨hwin.1, hreadyH⟩ hdemT
        have hroom : ∃ sign' j, z ∈ ((Q.family.test i).geometry.room sign' j).domain := by
          rcases hdem with ⟨j, p, -, -, hz⟩ | ⟨v, -, -, -, -, -, hz⟩
          · exact ⟨sign, j, (Q.family.test i).ownerRegion_subset_domain sign j .band hz⟩
          · exact ⟨v.sign, v.owner, (Q.family.test i).ownerRegion_subset_domain _ _ _ hz⟩
        rw [(hEv i).domain]
        exact (Classical.choose_spec (hrawEval i)).2 sign α z hroom r
          (by rw [(Q.tests i).input]; exact hr)
      · have hzr := (Q.family.test i).ownerRegion_subset_domain _ _ _ hz
        exact (hEv i).backgroundRaw_domain l v.sign v.label
          ⟨((Q.family.test i).room_ordinary_range hzr).1,
            hchart R ((Q.family.test i).room_ordinary_range hzr).2⟩
    retained_threshold_expressions := by
      intro e he
      exact ⟨e, Q.threshold.symm ▸ he, rfl⟩
    family_threshold_expressions := by
      intro e he
      exact ⟨e, Q.threshold ▸ he, rfl⟩
    family_ready := by
      intro i u hu
      simpa only [Q.threshold, (Q.tests i).path] using hu
    family_logarithm := fun i sign j z _ => PlannedFrom.restriction_log (Q.tests i) sign j j z
    full_forward_ray := by
      intro i u hu hr sign
      apply (Q.family.test i).geometry.root_ray (J.toCore hm).firstBand
        (J.toCore hm).firstBand_zero sign u
      rw [(Q.family.test i).geometry.common_start, (Q.tests i).start]
      apply (hs i).2.2 u _ hr
      rw [(T.test i).geometry_backstep]
      exact hu
    lifts := by
      intro i sign j
      exact congrFun (congrFun (hEv i).lift sign) j
  }
  have window : response.CoversSeedWindow := by
    refine ⟨response.threshold, response.threshold_expressions, ?_⟩
    intro i u time
    change (Q.family.test i).workingAnchor - (plan R).working.backstep ≤ u
    rw [(Q.tests i).anchor]
    exact keeps i u time
  refine ⟨response, s, anchor, Q.tests, window, ?_, hDB, ?_, hnewrooms, ⟨Ev₀, hEv⟩, ?_, hready,
    ⟨fun i j => congrFun (Q.tests i).epsilon j, fun i sign j _ _ _ => congrFun (Q.tests i |>.rooms sign j).2.1 _⟩⟩
  · intro t ht
    exact (hD t ht).trans (hB t ht)
  · intro L hL
    apply hgrowth (plan R).working ι Q.family Ev L (hq R) (hw R) hnewrooms
    · intro i
      refine ⟨?_, fun l sign α word z hz => (hEv i).backgroundRaw_jet l sign α word z hz⟩
      intro sign j z hz
      exact ⟨((Q.family.test i).room_ordinary_range hz).1,
        hchart R ((Q.family.test i).room_ordinary_range hz).2⟩
    · exact (packetRequest_refines_trans hL.refines (plan R).refines).growthDemand
    · exact .of_full (packetRequest_refines_trans hL.refines (plan R).refines).growthDemand
        (.of_bounds D.toUniformPacketBounds)
  · intro c i
    exact chartRawCovered_of_rooms_subset (member c).toPacketAtlas (T.test i)
      (Q.family.test i) (Q.tests i).path
      (congrArg OrdinaryTest.value (Q.tests i).ordinary)
      (Q.tests i).ownerRegion_subset
      (by rw [(Q.tests i).anchor]; exact later i)
      H (hmembercov c i)

end Hilbert16.RawPackets
