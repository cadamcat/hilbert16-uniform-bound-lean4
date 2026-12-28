import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.NativeRetainedResponseStates
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartSourceResponses
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.AtlasRegime
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Pending.RefinesTrans
import Hilbert16.RawPackets.ChartCohortProvenance
import Hilbert16.RawPackets.ChartCohortResponses
import Hilbert16.RawPackets.ChartCohortRestriction
/-! # Retained response recipes on smaller chart rooms

Restriction keeps each response's exact path and determination witness
while transporting evaluations and bounds to the smaller chart. The
restricted dispersal retains that recipe before its datum is selected.
Source: 03-separation.tex:62–112; 04-calculus.tex:90–158.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- Forget only the extra restriction witness when an existing constructor
needs its original common-threshold response contract.
Source: 03-separation.tex:91–112; 04-calculus.tex:90–122. -/
theorem RetainedChartCohortPlannedResponses.toPlannedResponses
    {J : FlagRawJet A word array E} {hm : 0 < m}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R}
    {g : PacketRequest m n k b → ℝ}
    (h : RetainedChartCohortPlannedResponses J hm plan g) :
    ChartCohortPlannedResponses J hm plan g := by
  intro β member R ι T hT hrooms seed H hH hcover hmember
  obtain ⟨response, start, anchor, restriction, spec⟩ :=
    h β member R ι T hT hrooms seed H hH hcover hmember
  exact ⟨response, spec⟩

/-- The same raw jet, whole plan and growth function carry the same retained
response recipe, independently of proofs of positivity.
Source: 04-calculus.tex:95–122. -/
theorem retainedChartResponses_of_metadata
    {J0 J1 : FlagRawJet A word array E} {hm0 hm1 : 0 < m}
    {P0 : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J0.toCore hm0) R}
    {P1 : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J1.toCore hm1) R}
    {g0 g1 : PacketRequest m n k b → ℝ}
    (hj : J0 = J1) (hp : HEq P0 P1) (hg : g0 = g1)
    (h : RetainedChartCohortPlannedResponses J0 hm0 P0 g0) :
    RetainedChartCohortPlannedResponses J1 hm1 P1 g1 := by
  subst J1
  have hp' : P0 = P1 := eq_of_heq hp
  subst P1
  subst g1
  exact h

end Hilbert16.RawPackets

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.RawPackets

open private chartTestRooms_restrict chartReevaluation_toNew from
  Hilbert16.RawPackets.ChartCohortRestriction

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C}

/-- The exact start restriction survives passage to the smaller chart:
only evaluations and bounds are transported, on the same family.
Source: 03-separation.tex:91–112; 04-calculus.tex:90–158. -/
theorem ChartDispersal.cohortRetainedResponses_restrict
    (X : ChartDispersal A word array E) (S : X.toFlagRawJet.ChartShrink E')
    (hsource : RetainedChartCohortPlannedResponses X.toFlagRawJet X.nodes_pos X.plan X.growthBound) :
    RetainedChartCohortPlannedResponses S.jet X.nodes_pos (X.restrictPlan S) X.growthBound := by
  intro β member R ι T hT hrooms seed H hH hcover hmembercov
  have hm := X.nodes_pos
  have hroom : ∀ i sign j, ((T.test i).geometry.room sign j).domain ⊆
      chartPreimage (T.test i) E'.domain := fun i => S.room_subset_of_flag hm (seed i)
  obtain ⟨resp, start, anchor, restriction, window, htr, hbg, hgr, hroomsE, ⟨seed₀, hre⟩, hmembercov, hready, hkeep⟩ :=
    hsource β member (E'.fitChartRequest R) ι T hT
      (fun i => FlagRawJet.ChartShrink.chartTestRooms_old S.inside (hroom i) (hrooms i))
      (fun i => S.flagToOld hm (seed i)) H hH hcover hmembercov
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
           threshold := resp.threshold
           threshold_expressions := resp.threshold_expressions
           seed_coverage := fun i z hw =>
             ⟨(resp.seed_coverage i z hw).1, fun v hv l hb ho hz =>
               ⟨(resp.seed_coverage i z hw).2 v hv l hb ho hz,
                 hroom' i _ _ ((resp.family.test i).ownerRegion_subset_domain _ _ _ hz)⟩⟩
           retained_threshold_expressions := resp.retained_threshold_expressions
           family_threshold_expressions := resp.family_threshold_expressions
           family_ready := resp.family_ready
           family_logarithm := resp.family_logarithm
           full_forward_ray := resp.full_forward_ray
           lifts := resp.lifts }, start, anchor, restriction, window, htr, hbg,
    fun L hL => S.labelGrowth_toNew hm hroom' (hgr L
      ⟨packetRequest_refines_trans hL.refines (E'.refines_fitChartRequest R), hL.retainedJoins,
        hL.derivatives, hL.maximumJoinEpsilon, hL.normalizations, hL.jetOrder,
        hL.taylorOrder, hL.backstep, hL.angularBufferPowers, hL.safeIntervalLength,
        hL.collarWindowConstant⟩),
    fun i => chartTestRooms_restrict S (hroom' i) (hroomsE i),
    ⟨fun i => S.toNew hm (seed₀ i) (hroom' i),
      fun i => chartReevaluation_toNew S hm (hre i) (hroom' i)⟩, hmembercov, hready, hkeep⟩


/-- Use the existing restricted dispersal constructor and its exact metadata
to retain the stronger recipe on that same constructed dispersal.
Source: 03-separation.tex:62–112; 04-calculus.tex:90–158. -/
theorem ChartDispersal.exists_restrict_with_retainedCohortSource
    (X : ChartDispersal A word array E) (S : X.toFlagRawJet.ChartShrink E')
    (hsource : RetainedChartCohortPlannedResponses X.toFlagRawJet X.nodes_pos X.plan X.growthBound) :
    ∃ Y : ChartDispersal A word array E',
      Y.freeDomain = S.free ∧ Y.toFlagRawJet = S.jet ∧
      HEq Y.plan (X.restrictPlan S) ∧ Y.growthBound = X.growthBound ∧
      Y.growthJetOrder = X.growthJetOrder ∧ Y.growthSideWeight = X.growthSideWeight ∧
      RetainedChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound := by
  obtain ⟨Y, hfree, hjet, hplan, hgrowth, hjetOrder, hsideWeight, _⟩ :=
    X.exists_restrict_with_cohortSource S hsource.toPlannedResponses
  refine ⟨Y, hfree, hjet, hplan, hgrowth, hjetOrder, hsideWeight, ?_⟩
  exact retainedChartResponses_of_metadata hjet.symm hplan.symm hgrowth.symm
    (X.cohortRetainedResponses_restrict S hsource)

end Hilbert16.OneRateLayers

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPackets ChartDispersal

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Native layer data supply a restricted source and its complete response
states at every allowed chart shrink. The source, regime and selected datum
precede all finite response requests; their starts remain member dependent.
Source: 03-separation.tex:91–112; 04-calculus.tex:90–158; 07-regular.tex:558–612. -/
theorem layer_restricted_registeredRetainedResponses
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    {E' : FlagChartExtension D}
    (shrink : (layerChartDispersal X C hC A word
      (layer_chartColumnStructure X C hC A word)).toFlagRawJet.ChartShrink E') :
    let original := layerChartDispersal X C hC A word (layer_chartColumnStructure X C hC A word)
    ∃ Y : ChartDispersal A word (layerExtractedArray X C A word) E',
      Y.freeDomain = shrink.free ∧ Y.toFlagRawJet = shrink.jet ∧
      HEq Y.plan (original.restrictPlan shrink) ∧ Y.growthBound = original.growthBound ∧
      Y.growthJetOrder = original.growthJetOrder ∧ Y.growthSideWeight = original.growthSideWeight ∧
      RetainedChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound ∧
      ∃ W : PacketRegimeWitness Y.core, RegisteredRetainedSourceResponses Y W := by
  let original := layerChartDispersal X C hC A word (layer_chartColumnStructure X C hC A word)
  obtain ⟨Y, hfree, hjet, hplan, hgrowth, hjetOrder, hsideWeight, recipe⟩ :=
    original.exists_restrict_with_retainedCohortSource shrink
      (layer_cohortRetainedResponses X C hC A word)
  obtain ⟨W⟩ := (Y.toFlagRawJet.toAtlas Y.nodes_pos).nonempty_regime
  exact ⟨Y, hfree, hjet, hplan, hgrowth, hjetOrder, hsideWeight, recipe, W,
    retainedChartRecipe_registeredResponses Y W recipe⟩

end Hilbert16.OneRateLayers
