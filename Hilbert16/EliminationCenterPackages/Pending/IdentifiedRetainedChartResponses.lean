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
import Hilbert16.EliminationCenterPackages.Pending.RestrictedRetainedChartResponses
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
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
/-! # Retained response states under primitive identification

Identifying the represented primitive transports the evaluations and bounds
on the same controlled family. Its exact path and determination restrictions
survive, including after a subsequent chart restriction.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.RawPackets

open private reidFlagEvToOld reidFlagResponse reidEvToNew reidLabelGrowth from
  Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification

variable {a m n k : ℕ} {K0 K1 : ScalarKernel a}
  {model0 : PrimitiveCertificate K0} {model1 : PrimitiveCertificate K1}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {A0 : PrimitiveFlagMap model0 D} {word0 : List (Fin a)}
  {array : PairedArray m n b} {E : FlagChartExtension D}

/-- Transport a retained recipe on the unchanged family, with the same
start and anchor witnesses. Only its primitive evaluations are identified.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122. -/
theorem FlagRawJet.cohortRetainedResponses_reidentifyPrimitive
    (J : FlagRawJet A0 word0 array E) (hm : 0 < m)
    (P : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R)
    (g : PacketRequest m n k b → ℝ)
    (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
    (hAgreement : PrimitiveJetAgreement A0 word0 A1 word1)
    (h : RetainedChartCohortPlannedResponses J hm P g) :
    RetainedChartCohortPlannedResponses (J.reidentifyPrimitive A1 word1 hAgreement) hm
      (fun R => J.reidentifyPrimitivePlan A1 word1 hAgreement hm (P R)) g := by
  intro β member R ι T hT hrooms seed H hH hcover hmember
  obtain ⟨response, start, anchor, restriction, window, htr, hbg, hgr, hr, ⟨seed₀, hre⟩, hmem, hready, hkeep⟩ :=
    h β member R ι T hT hrooms
      (fun i => reidFlagEvToOld hAgreement (seed i)) H hH hcover hmember
  refine ⟨reidFlagResponse hAgreement response, start, anchor, restriction, window, htr, hbg,
    fun L hL => reidLabelGrowth hAgreement (hgr L hL), hr,
    ⟨fun i => reidEvToNew hAgreement (seed₀ i), fun i => ?_⟩, hmem, hready, hkeep⟩
  exact {
    lift := (hre i).lift
    domain := (hre i).domain
    raw_jet := (hre i).raw_jet
    background_jet := (hre i).background_jet
    backgroundRaw_domain := (hre i).backgroundRaw_domain
    backgroundRaw_jet := (hre i).backgroundRaw_jet
    cutoff_domain := (hre i).cutoff_domain
    cutoff_jet := (hre i).cutoff_jet
    cutoff_overlap := (hre i).cutoff_overlap }

private theorem retainedResponses_of_pointwise_metadata
    {A1 : PrimitiveFlagMap model1 D} {word1 : List (Fin a)}
    {J0 J1 : FlagRawJet A1 word1 array E} {hm0 hm1 : 0 < m}
    {P0 : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J0.toCore hm0) R}
    {P1 : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J1.toCore hm1) R}
    {g0 g1 : PacketRequest m n k b → ℝ}
    (hj : J0 = J1) (hp : ∀ R, HEq (P0 R) (P1 R)) (hg : g0 = g1)
    (h : RetainedChartCohortPlannedResponses J0 hm0 P0 g0) :
    RetainedChartCohortPlannedResponses J1 hm1 P1 g1 := by
  subst J1
  have hp' : P0 = P1 := funext fun R => eq_of_heq (hp R)
  subst P1
  subst g1
  exact h

/-- The actual selected identification retains its whole-plan response
recipe through its jet, pointwise plan and growth identities.
Source: 04-calculus.tex:95–122. -/
theorem ChartDispersal.cohortRetainedResponses_reidentifyPrimitive
    (X : ChartDispersal A0 word0 array E)
    (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
    (hAgreement : PrimitiveJetAgreement A0 word0 A1 word1)
    (h : RetainedChartCohortPlannedResponses X.toFlagRawJet X.nodes_pos X.plan X.growthBound) :
    let Y := X.reidentifyPrimitive A1 word1 hAgreement
    RetainedChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound := by
  let c := X.reidentifyPrimitiveData A1 word1 hAgreement
  exact retainedResponses_of_pointwise_metadata c.jet.symm
    (fun R => (c.plan R).symm) c.growthBound.symm
    (X.toFlagRawJet.cohortRetainedResponses_reidentifyPrimitive X.nodes_pos X.plan
      X.growthBound A1 word1 hAgreement h)

end Hilbert16.OneRateLayers

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPackets ChartDispersal

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K K1 : ScalarKernel a}
  {model1 : PrimitiveCertificate K1}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Original native layer data and a primitive identity supply the identified
source, its retained recipe and its complete selected-datum state image.
Source: 07-regular.tex:558–612; 04-calculus.tex:95–122. -/
theorem layer_identified_registeredRetainedResponses
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
    (hAgreement : PrimitiveJetAgreement A word A1 word1) :
    let original := layerChartDispersal X C hC A word (layer_chartColumnStructure X C hC A word)
    let Y := original.reidentifyPrimitive A1 word1 hAgreement
    RetainedChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound ∧
      ∃ W : PacketRegimeWitness Y.core, RegisteredRetainedSourceResponses Y W := by
  let original := layerChartDispersal X C hC A word (layer_chartColumnStructure X C hC A word)
  let Y := original.reidentifyPrimitive A1 word1 hAgreement
  have recipe := original.cohortRetainedResponses_reidentifyPrimitive A1 word1 hAgreement
    (layer_cohortRetainedResponses X C hC A word)
  obtain ⟨W⟩ := (Y.toFlagRawJet.toAtlas Y.nodes_pos).nonempty_regime
  exact ⟨recipe, W, retainedChartRecipe_registeredResponses Y W recipe⟩

/-- Identify the native source first, then construct an allowed smaller chart
with its same retained recipe and complete response-state registration.
All source and regime choices precede every later finite request.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122;
07-regular.tex:558–612. -/
theorem layer_identified_restricted_registeredRetainedResponses
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
    (hAgreement : PrimitiveJetAgreement A word A1 word1)
    {E' : FlagChartExtension D}
    (shrink : ((layerChartDispersal X C hC A word (layer_chartColumnStructure X C hC A word)
      ).reidentifyPrimitive A1 word1 hAgreement).toFlagRawJet.ChartShrink E') :
    let original := (layerChartDispersal X C hC A word (layer_chartColumnStructure X C hC A word)
      ).reidentifyPrimitive A1 word1 hAgreement
    ∃ Y : ChartDispersal A1 word1 (layerExtractedArray X C A word) E',
      Y.freeDomain = shrink.free ∧ Y.toFlagRawJet = shrink.jet ∧
      HEq Y.plan (original.restrictPlan shrink) ∧ Y.growthBound = original.growthBound ∧
      Y.growthJetOrder = original.growthJetOrder ∧ Y.growthSideWeight = original.growthSideWeight ∧
      RetainedChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound ∧
      ∃ W : PacketRegimeWitness Y.core, RegisteredRetainedSourceResponses Y W := by
  let original := (layerChartDispersal X C hC A word (layer_chartColumnStructure X C hC A word)
    ).reidentifyPrimitive A1 word1 hAgreement
  obtain ⟨recipe, _⟩ := layer_identified_registeredRetainedResponses X C hC A word
    A1 word1 hAgreement
  obtain ⟨Y, hfree, hjet, hplan, hgrowth, hjetOrder, hsideWeight, recipeY⟩ :=
    original.exists_restrict_with_retainedCohortSource shrink recipe
  obtain ⟨W⟩ := (Y.toFlagRawJet.toAtlas Y.nodes_pos).nonempty_regime
  exact ⟨Y, hfree, hjet, hplan, hgrowth, hjetOrder, hsideWeight, recipeY,
    W, retainedChartRecipe_registeredResponses Y W recipeY⟩

end Hilbert16.OneRateLayers
