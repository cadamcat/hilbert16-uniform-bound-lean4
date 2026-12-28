import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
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
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedTestStartRestriction
import Hilbert16.OneRateLayers.PathSupply.SeedFamily
import Hilbert16.OneRateLayers.Pending.AtlasRegime
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Pending.RegimeTargets
/-! # Native response states in the original selected availability

Native anchor tests supply the chart contexts and free rules. The concrete
response retains those data through its exact start restriction, and its
complete bounded states register in the original source datum.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–122.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.ChartDispersal

open Set Filter Hilbert16.Blueprint Hilbert16.RawPackets Hilbert16.OneRateLayers.PathSupply

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- A response produced on native anchors carries an exact restriction,
its retained source laws and full state identity in the same selected datum.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–122. -/
def RegisteredRetainedSourceResponses (X : ChartDispersal A word array E)
    (W : PacketRegimeWitness X.core) : Prop :=
  ∀ R : PacketRequest m n k b,
    ∃ T : PacketTargets X.core (X.plan R).working,
      ∃ I : IndependentAnchorTests T (X.plan R).comparisons,
        ∃ response : PacketResponse I.family I.evaluation,
          ∃ (start anchor : ℕ → ℝ),
            (∀ q, PacketTestStartRestriction (I.family.test q) (response.family.test q)
              (start q) (anchor q)) ∧
            Nonempty (OrdinaryAnchorProfileData I) ∧
            (∀ q, ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos (response.evaluation q)) ∧
            (∀ q, SuppliedTest E (response.family.test q) (response.evaluation q).lift) ∧
            (∀ q, FollowsFreeRules (response.family.test q).path) ∧
            (∀ q, ChartTestRooms E (response.family.test q)) ∧
            (∀ L : PacketRequest m n k b, L.GrowthExtension R →
              PacketLabelGrowth response.family response.evaluation L (X.growthBound L)) ∧
            ∃ history : ℕ → (suppliedFreePacketDataOf X W).availability.History,
              ∀ q, (suppliedFreePacketDataOf X W).availability.state (history q) =
                chartMemberState response.family response.evaluation response.bounds q

/-- Construct the anchor family and its common coverage internally. The
response's restriction supplies the chart path context and free rules;
completeness of the selected source datum registers the entire state.
The finite family has common bounds; starts may depend on its member.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–122. -/
theorem retainedChartRecipe_registeredResponses (X : ChartDispersal A word array E)
    (W : PacketRegimeWitness X.core)
    (recipe : RetainedChartCohortPlannedResponses X.toFlagRawJet X.nodes_pos X.plan X.growthBound) :
    RegisteredRetainedSourceResponses X W := by
  classical
  intro R
  obtain ⟨T⟩ := nonempty_packetTargets X.core W (X.plan R).working
  obtain ⟨I, profile, _, _, _, _, _, supplied, free, rooms⟩ :=
    exists_chart_seedFamily X 0 (fun e => Fin.elim0 e) R T (fun _ e => Fin.elim0 e)
  obtain ⟨H, hH, coverage⟩ := X.family_coverage R I.family rooms
  obtain ⟨response, start, anchor, restriction, _, _, _, growth, rooms',
      ⟨seed, reevaluation⟩, _, _⟩ :=
    recipe Empty (fun _ => X.core) R ℕ I.family I.comparisons rooms
      (fun q => (I.evaluation q).flag) H hH coverage (fun e => nomatch e)
  have background : ∀ q,
      ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos (response.evaluation q) := by
    intro q
    refine ⟨fun sign j z hz => ⟨
      ((response.family.test q).room_ordinary_range hz).1,
      X.ordinary_chart R ((response.family.test q).room_ordinary_range hz).2⟩, ?_⟩
    intro l sign α w z hz
    exact (reevaluation q).backgroundRaw_jet l sign α w z hz
  have supplied' : ∀ q, SuppliedTest E (response.family.test q) (response.evaluation q).lift := by
    intro q
    have hlift : (response.evaluation q).lift = (I.evaluation q).lift :=
      funext fun sign => funext fun j => response.lifts q sign j
    rw [hlift]
    exact SuppliedTest.of_startRestriction (restriction q) (supplied q)
  have free' : ∀ q, FollowsFreeRules (response.family.test q).path := by
    intro q
    rw [(restriction q).path]
    exact free q
  have good : ∀ q, PlannedFreeStateWithRooms X
      (chartMemberState response.family response.evaluation response.bounds q) := by
    intro q
    exact ⟨⟨⟨⟨background q, supplied' q⟩, free' q⟩, R, rfl⟩, rooms' q⟩
  choose history history_eq using fun q =>
    (suppliedFreePacketDataOf_history_iff X W _).2 (good q)
  exact ⟨T, I, response, start, anchor, restriction, profile, background,
    supplied', free', rooms', growth, history, history_eq⟩

end Hilbert16.OneRateLayers.ChartDispersal

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPackets ChartDispersal

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The actual layer source supplies its regime, response construction and
all native tests. No response, source-state or admission premise is required.
Source: 07-regular.tex:511–641; 03-separation.tex:91–112; 04-calculus.tex:95–122. -/
theorem layer_registeredRetainedResponses (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    let Y := layerChartDispersal X C hC A word (layer_chartColumnStructure X C hC A word)
    ∃ W : PacketRegimeWitness Y.core, RegisteredRetainedSourceResponses Y W := by
  let Y := layerChartDispersal X C hC A word (layer_chartColumnStructure X C hC A word)
  obtain ⟨W⟩ := (Y.toFlagRawJet.toAtlas Y.nodes_pos).nonempty_regime
  exact ⟨W, retainedChartRecipe_registeredResponses Y W
    (layer_cohortRetainedResponses X C hC A word)⟩

end Hilbert16.OneRateLayers
