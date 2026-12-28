import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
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
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedTestStartRestriction
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.RawDomainRetag
import Hilbert16.RawPackets.LayerCohortResponses
import Hilbert16.RawPackets.Pending.RetainedCoveredFamilyChartResponse
/-! # Native chart responses with retained source states

The exact start restriction retains the chart context and free rules of
native anchor tests. The resulting bounded states belong to the selected
original datum before any later finite request.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–122.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The concrete recipe retains its complete path and determination witness,
with a threshold per fixed controlled family and starts per member.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
abbrev RetainedChartCohortPlannedResponses (J : FlagRawJet A word array E) (hm : 0 < m)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R)
    (g : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (β : Type) (member : β → PacketCore (FlagLift F) F n b)
    (R : PacketRequest m n k b) (ι : Type)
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
      (∀ l sign j t ht matchAt, (response.bounds.background_transition l sign j t ht matchAt).truncation =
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
      response.KeepsJoins


end Hilbert16.RawPackets

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPackets

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Native layer bounds and growth supply every datum of the response
constructor, including its retained start restriction.
Source: 07-regular.tex:511–641; 03-separation.tex:91–112. -/
theorem layer_cohortRetainedResponses (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    let Y := layerChartDispersal X C hC A word (layer_chartColumnStructure X C hC A word)
    RetainedChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound := by
  dsimp only
  intro β member
  exact chartResponse_of_covered_family_with_startRestrictions (layerJet X C hC A word) (layerMap_nodes_pos A) member
    (layerRequestPlan X C hC A word) _ 0 (fun _ => Nat.zero_le _) 0
    (fun _ => (PacketRequest.minimumSideWeight_positive _).le)
    (layerRequestPlan_chart X C hC A word)
    (layerRequestPlan_background_bounded X C hC A word)
    (fun R' _ T hT hrooms seed E' hE window =>
      (layer_plannedRawBounds X C hC A word R' T seed E' hT hrooms hE window).imp (fun _ h => h.1))
    ((exists_layerFamilyGrowth X C hC A word).choose_spec.shapeRep.growthFrom 0)
    (fun _ _ => rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)
    (layerJet_raw_domain_retag X C hC A word)
    (fun R' l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)


end Hilbert16.OneRateLayers
