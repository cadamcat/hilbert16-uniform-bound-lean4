import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeDispersal
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.DispersalPieces
import Hilbert16.AdditiveA.Pending.ChargePlanBackground
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.IdentifiedRetainedChartResponses
import Hilbert16.EliminationCenterPackages.Pending.NativeRetainedResponseStates
import Hilbert16.EliminationCenterPackages.Pending.RestrictedRetainedChartResponses
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartSourceResponses
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Dispersal
import Hilbert16.MixedLayers.Charge.Pending.RawDomainRetag
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.MixedLayers.Weighted.Pending.RawDomainRetag
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.AtlasRegime
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.RawPackets.AdditiveCohortResponses
import Hilbert16.RawPackets.CanonicalAdditiveDispersal
import Hilbert16.RawPackets.ChargeCohortResponses
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
import Hilbert16.RawPackets.Pending.RetainedCoveredFamilyChartResponse
import Hilbert16.RawPackets.StableCohortResponses
import Hilbert16.RawPackets.WeightedCohortResponses
/-! # Retained response sources for native primitive dispersals

Native stable, mixed and additive constructors retain each response's
exact path and determination restriction. Their selected source data
register the complete bounded states, also after primitive identification
and restriction to a smaller ordinary chart.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122;
06-additive.tex:1209–1265,1690–1748; 07-regular.tex:558–612;
08-mixed.tex:438–478,1138–1190,1380–1423.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers
open Set Filter Hilbert16.RawPackets Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The native chart constructor retains its exact start restriction after
context and cohort coverage have been joined on the supplied family.
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112`. -/
theorem stable_cohortRetainedResponses (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    let Y := stableChartDispersal X C hC A word (stable_chartColumnStructure X C hC A word)
    RetainedChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound := by
  dsimp only
  intro β member
  exact chartResponse_of_covered_family_with_startRestrictions (stableJet X C hC A word) (stableMap_nodes_pos A) member
    (stableRequestPlan X C hC A word) _ 0 (fun _ => Nat.zero_le _) 0
    (fun _ => (PacketRequest.minimumSideWeight_positive _).le)
    (stableRequestPlan_chart X C hC A word)
    (stableRequestPlan_background_bounded X C hC A word)
    (fun R' _ T hT hrooms seed E' hE window =>
      (stable_plannedRawBounds X C hC A word R' T seed E' hT hrooms hE window).imp (fun _ h => h.1))
    ((exists_stableFamilyGrowth X C hC A word).choose_spec.shapeRep.growthFrom 0)
    (fun _ _ => rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)
    (stableJet_raw_domain_retag X C hC A word)
    (fun R' l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)


/-- Native stable data supply the source regime and whole registered response
states, without a response or source-state premise.
Source: 07-regular.tex:558–612; 03-separation.tex:91–112. -/
theorem stable_registeredRetainedResponses (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    let Y := stableChartDispersal X C hC A word (stable_chartColumnStructure X C hC A word)
    ∃ W : PacketRegimeWitness Y.core, ChartDispersal.RegisteredRetainedSourceResponses Y W := by
  let Y := stableChartDispersal X C hC A word (stable_chartColumnStructure X C hC A word)
  obtain ⟨W⟩ := (Y.toFlagRawJet.toAtlas Y.nodes_pos).nonempty_regime
  exact ⟨W, ChartDispersal.retainedChartRecipe_registeredResponses Y W
    (stable_cohortRetainedResponses X C hC A word)⟩

end Hilbert16.OneRateLayers

namespace Hilbert16.MixedLayers
open Set Filter Hilbert16.RawPackets Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A) (array : PairedArray m n b)


/-- The native chart constructor retains its exact start restriction after
context and cohort coverage have been joined on the supplied family.
Source: `08-mixed.tex:438–517,1138–1423`; `03-separation.tex:91–112`. -/
theorem cohortRetainedResponses (harray : array = X.array) :
    let Y := X.dispersal array harray
    RetainedChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound := by
  dsimp only
  intro β member
  exact chartResponse_of_covered_family_with_startRestrictions (X.jet array) X.nodes_pos member (X.plan array) _ 2 (X.plan_jetOrder array)
    (2 + X.extraWeight) (X.extra_sideWeight array)
    (X.plan_chart array) (X.background_bounded array)
    (fun R' _ T hT hrooms seed E' hE window => X.plannedRawBounds array harray R' T hT hrooms seed E' hE window)
    (X.exists_familyGrowth array).choose_spec.shapeRep
    (fun _ _ => rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)
    (X.raw_domain_retag array)
    (fun R' l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)


/-- The native mixed chart supplies its regime and complete response states.
Source: 08-mixed.tex:1138–1190,1380–1423; 03-separation.tex:91–112. -/
theorem registeredRetainedResponses (harray : array = X.array) :
    let Y := X.dispersal array harray
    ∃ W : PacketRegimeWitness Y.core, ChartDispersal.RegisteredRetainedSourceResponses Y W := by
  let Y := X.dispersal array harray
  obtain ⟨W⟩ := (Y.toFlagRawJet.toAtlas Y.nodes_pos).nonempty_regime
  exact ⟨W, ChartDispersal.retainedChartRecipe_registeredResponses Y W
    (X.cohortRetainedResponses array harray)⟩

end MixedWeightedChart
end Hilbert16.MixedLayers

namespace Hilbert16.MixedLayers
open Set Filter Hilbert16.RawPackets Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedChargeChart

variable (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)


/-- The native chart constructor retains its exact start restriction after
context and cohort coverage have been joined on the supplied family.
Source: `08-mixed.tex:438–517,1138–1423`; `03-separation.tex:91–112`. -/
theorem cohortRetainedResponses (harray : array = X.array) :
    let Y := X.dispersal array harray
    RetainedChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound := by
  dsimp only
  intro β member
  exact chartResponse_of_covered_family_with_startRestrictions (X.jet array) X.nodes_pos member (X.plan array) _
    0 (fun _ => Nat.zero_le _) 0 (fun _ => (PacketRequest.minimumSideWeight_positive _).le)
    (X.plan_chart array) (X.background_bounded array)
    (fun R' _ T hT _ seed E' hE window => X.plannedRawBounds array harray R' T hT seed E' hE window)
    ((X.exists_familyGrowth array).choose_spec.shapeRep.growthFrom 0)
    (fun c => c.elim) (fun c => c.elim) (fun c => c.elim)
    (X.raw_domain_retag array)
    (fun R' l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)


/-- The native mixed chart supplies its regime and complete response states.
Source: 08-mixed.tex:1138–1190,1380–1423; 03-separation.tex:91–112. -/
theorem registeredRetainedResponses (harray : array = X.array) :
    let Y := X.dispersal array harray
    ∃ W : PacketRegimeWitness Y.core, ChartDispersal.RegisteredRetainedSourceResponses Y W := by
  let Y := X.dispersal array harray
  obtain ⟨W⟩ := (Y.toFlagRawJet.toAtlas Y.nodes_pos).nonempty_regime
  exact ⟨W, ChartDispersal.retainedChartRecipe_registeredResponses Y W
    (X.cohortRetainedResponses array harray)⟩

end MixedChargeChart
end Hilbert16.MixedLayers

namespace Hilbert16.OneRateLayers
open Set Filter Hilbert16.RawPackets Hilbert16.Blueprint Hilbert16.AdditiveA

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The same chosen additive prefix and plan retain the exact response
restriction after context and cohort coverage have been joined.
Source: `06-additive.tex:1209–1748`; `03-separation.tex:91–112`. -/
theorem additive_cohortRetainedResponses (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    let Y := additiveChartDispersal hmodel X G word
    RetainedChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound := by
  let pieces := exists_additiveDispersalPieces hmodel X G word
  let pd := pieces.choose
  let growthBound := pieces.choose_spec.choose
  let hpieces := pieces.choose_spec.choose_spec
  let hpd := hpieces.2.2.2.2.1
  change RetainedChartCohortPlannedResponses (additivePrefixJet hmodel X G word pd)
    (additiveMap_nodes_pos hmodel G) (additivePrefixPlan hmodel X G word pd) growthBound
  intro β member
  exact chartResponse_of_covered_family_with_startRestrictions _ _ member _ growthBound
    0 (fun _ => Nat.zero_le _) 0 (fun _ => (PacketRequest.minimumSideWeight_positive _).le)
    (additiveRequestPlan_chart hmodel X G word (additiveChartData G) pd)
    (additivePrefixPlan_background_bounded hmodel X G word pd)
    (fun R' _ T hT hrooms seed E' hE window =>
      (additivePrefix_plannedRawBounds hmodel X G word pd hpd R' T seed E' hT hrooms hE window).imp
        fun _ h => h.1)
    (hpieces.2.2.1.growthFrom 0) hpd.cutoff_domain hpd.cutoff_tag hpd.cutoff_value
    hpd.raw_domain_retag (additivePrefixPlan_backgroundCutoff_pos hmodel X G word pd)


/-- The chosen native additive prefix supplies its regime and complete states.
Source: 06-additive.tex:1209–1265,1690–1748; 03-separation.tex:91–112. -/
theorem additive_registeredRetainedResponses (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    let Y := additiveChartDispersal hmodel X G word
    ∃ W : PacketRegimeWitness Y.core, ChartDispersal.RegisteredRetainedSourceResponses Y W := by
  let Y := additiveChartDispersal hmodel X G word
  obtain ⟨W⟩ := (Y.toFlagRawJet.toAtlas Y.nodes_pos).nonempty_regime
  exact ⟨W, ChartDispersal.retainedChartRecipe_registeredResponses Y W
    (additive_cohortRetainedResponses hmodel X G word)⟩

end Hilbert16.OneRateLayers

namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.AdditiveA

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The actual canonical additive prefix retains the response restriction
with its same selected numerical growth bound.
Source: 06-additive.tex:1209–1265,1690–1748; 03-separation.tex:91–112. -/
theorem canonicalAdditive_cohortRetainedResponses (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    let Y := canonicalAdditiveChartDispersal hmodel X G word
    RetainedChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound := by
  let pieces := exists_canonicalAdditiveDispersalPieces hmodel X G word
  let pd := additivePrefixData_mk hmodel X G word
  let growthBound := pieces.choose
  let hpieces := pieces.choose_spec
  let hpd := hpieces.2.2.2.2.1
  change RetainedChartCohortPlannedResponses (additivePrefixJet hmodel X G word pd)
    (additiveMap_nodes_pos hmodel G) (additivePrefixPlan hmodel X G word pd) growthBound
  intro β member
  exact chartResponse_of_covered_family_with_startRestrictions _ _ member _ growthBound
    0 (fun _ => Nat.zero_le _) 0 (fun _ => (PacketRequest.minimumSideWeight_positive _).le)
    (additiveRequestPlan_chart hmodel X G word (additiveChartData G) pd)
    (additivePrefixPlan_background_bounded hmodel X G word pd)
    (fun R' _ T hT hrooms seed E' hE window =>
      (additivePrefix_plannedRawBounds hmodel X G word pd hpd R' T seed E' hT hrooms hE window).imp
        fun _ h => h.1)
    (hpieces.2.2.1.growthFrom 0) hpd.cutoff_domain hpd.cutoff_tag hpd.cutoff_value
    hpd.raw_domain_retag (additivePrefixPlan_backgroundCutoff_pos hmodel X G word pd)


/-- The actual canonical additive construction supplies complete response states.
Source: 06-additive.tex:1209–1265,1690–1748; 03-separation.tex:91–112. -/
theorem canonicalAdditive_registeredRetainedResponses (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    let Y := canonicalAdditiveChartDispersal hmodel X G word
    ∃ W : PacketRegimeWitness Y.core, ChartDispersal.RegisteredRetainedSourceResponses Y W := by
  let Y := canonicalAdditiveChartDispersal hmodel X G word
  obtain ⟨W⟩ := (Y.toFlagRawJet.toAtlas Y.nodes_pos).nonempty_regime
  exact ⟨W, ChartDispersal.retainedChartRecipe_registeredResponses Y W
    (canonicalAdditive_cohortRetainedResponses hmodel X G word)⟩

end Hilbert16.RawPackets


namespace Hilbert16.OneRateLayers
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPackets

variable {a m n k : ℕ} {K0 K1 : ScalarKernel a}
  {model0 : PrimitiveCertificate K0} {model1 : PrimitiveCertificate K1}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {A0 : PrimitiveFlagMap model0 D} {word0 : List (Fin a)}
  {array : PairedArray m n b} {E E' : FlagChartExtension D}

/-- Identify the actual source first and construct its smaller-chart response
source with exact plan and numerical metadata before all finite requests.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122. -/
theorem ChartDispersal.exists_identified_restrict_registeredRetainedSource
    (X : ChartDispersal A0 word0 array E)
    (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
    (hAgreement : PrimitiveJetAgreement A0 word0 A1 word1)
    (shrink : (X.reidentifyPrimitive A1 word1 hAgreement).toFlagRawJet.ChartShrink E')
    (recipe : RetainedChartCohortPlannedResponses X.toFlagRawJet X.nodes_pos X.plan X.growthBound) :
    let identified := X.reidentifyPrimitive A1 word1 hAgreement
    ∃ Y : ChartDispersal A1 word1 array E',
      Y.freeDomain = shrink.free ∧ Y.toFlagRawJet = shrink.jet ∧
      HEq Y.plan (identified.restrictPlan shrink) ∧ Y.growthBound = identified.growthBound ∧
      Y.growthJetOrder = identified.growthJetOrder ∧ Y.growthSideWeight = identified.growthSideWeight ∧
      RetainedChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound ∧
      ∃ W : PacketRegimeWitness Y.core, RegisteredRetainedSourceResponses Y W := by
  let identified := X.reidentifyPrimitive A1 word1 hAgreement
  obtain ⟨Y, hfree, hjet, hplan, hgrowth, hjetOrder, hsideWeight, recipeY⟩ :=
    identified.exists_restrict_with_retainedCohortSource shrink
      (X.cohortRetainedResponses_reidentifyPrimitive A1 word1 hAgreement recipe)
  obtain ⟨W⟩ := (Y.toFlagRawJet.toAtlas Y.nodes_pos).nonempty_regime
  exact ⟨Y, hfree, hjet, hplan, hgrowth, hjetOrder, hsideWeight, recipeY,
    W, retainedChartRecipe_registeredResponses Y W recipeY⟩

end Hilbert16.OneRateLayers
