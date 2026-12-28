import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.Dispersal
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Pending.PathSupplyFreeRules
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
import Hilbert16.OneRateLayers.Pending.AtlasRegime
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
/-!
# Safe layer packets from the chart room path supply

The existing room path construction supplies the same packet core and plan
before the layer library chooses its packet selector.
Source: 03-separation.tex:78–112; 04-calculus.tex:141–158; 07-regular.tex:433–641.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.ChartDispersal
open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The same concrete construction retains both source laws, the original
response and the growth constants before its witness is selected. Starts
for smaller rooms may depend on the individual member.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,90–158. -/
theorem exists_construction_of_safe_from_rooms_with_sourceRetention (X : ChartDispersal A word array E)
    (h : SafeResponses X.core X.plan) :
    ∃ P : PrimitivePacketConstruction A word, P.core.tree.array = array ∧ EveryColumnSafe P ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions P.data.uniform_forward_anchors ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains P.data.uniform_forward_anchors ∧
      P.data.uniform_forward_anchors.growthBound = X.growthBound ∧
      HEq P.data.planned_response (suppliedFreePlannedResponse X) := by
  let Y := X.toFlagRawJet.toAtlas X.nodes_pos
  obtain ⟨W⟩ := Y.nonempty_regime
  let D := X.suppliedFreePacketDataOf W
  have metadata := X.suppliedFreePacketDataOf_chartMetadata W
  have retained := X.suppliedFreePacketDataOf_sourceRetention W
  obtain ⟨hD, hgrowth, hrooms, hresponse, -, hstates⟩ := metadata
  refine ⟨{ Tag := FlagLift F
            core := X.core
            data := D
            chart_domain := Y.chart_domain
            scale_identity := Y.scale_identity
            background_identity := Y.background_identity
            reference_covered := Y.reference_covered
            actual_jet := Y.actual_jet }, X.tree_array, ?_,
    retained.1, retained.2, hgrowth, hresponse⟩
  change SafeResponses X.core D.plan
  rw [hD]
  exact h

/-- The proved room path supply produces the packet with its original safety certificate. -/
theorem exists_construction_of_safe_from_rooms (X : ChartDispersal A word array E)
    (h : SafeResponses X.core X.plan) :
    ∃ P : PrimitivePacketConstruction A word, P.core.tree.array = array ∧ EveryColumnSafe P := by
  obtain ⟨P, harray, hsafe, _⟩ := X.exists_construction_of_safe_from_rooms_with_sourceRetention h
  exact ⟨P, harray, hsafe⟩

end Hilbert16.OneRateLayers.ChartDispersal

namespace Hilbert16.OneRateLayers
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Select the same layer extraction and column safety through the room path factory. -/
theorem exists_layerExtracted_packets_from_rooms_with_sourceRetention {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : LayerCertificate K S)
    (hC : B.Compatible C) {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    ∃ P : PrimitivePacketConstruction A word,
      P.core.tree.array = layerExtractedArray X C A word ∧ EveryColumnSafe P ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions P.data.uniform_forward_anchors ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains P.data.uniform_forward_anchors := by
  obtain ⟨P, harray, hsafe, hcut, hrebase, _⟩ :=
    (layerChartDispersal X C hC A word (layer_chartColumnStructure X C hC A word)).exists_construction_of_safe_from_rooms_with_sourceRetention
      (layer_anchoredResponses X C hC A word).safe
  exact ⟨P, harray, hsafe, hcut, hrebase⟩

/-- The original array and every-column safety follow from the same retained construction. -/
theorem exists_layerExtracted_packets_from_rooms {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : LayerCertificate K S)
    (hC : B.Compatible C) {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    ∃ P : PrimitivePacketConstruction A word,
      P.core.tree.array = layerExtractedArray X C A word ∧ EveryColumnSafe P := by
  obtain ⟨P, harray, hsafe, _⟩ := exists_layerExtracted_packets_from_rooms_with_sourceRetention X C hC A word
  exact ⟨P, harray, hsafe⟩

end Hilbert16.OneRateLayers
