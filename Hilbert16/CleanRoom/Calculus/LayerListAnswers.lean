import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CutoffCrossLoss
import Hilbert16.CleanRoom.Calculus.CutoffFactorControl
import Hilbert16.CleanRoom.Calculus.DispersalListReply
import Hilbert16.CleanRoom.Calculus.LayerListLaw
import Hilbert16.CleanRoom.Calculus.LayerPlanLaws
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PlannedListAnswers
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.WeakenSame
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
/-! # The one-member list of a layer jet

The plans of a layer jet, planned again on fitted rooms, answer the lists of its repetitions: every ready column of the
jet is safe, its plans read no angle, side weight or backstep of the request before the ceiling, their jet order is that
of the request and their Taylor order that of the request or one, and they name the domains their request names. Over a
served chart of the layer core with a room service, read at the marks, with terminal marks free, pruned at its zero
prefixes and with a regime, the one-member list of the layer jet, with the jet as its frame, has the law of a list: its
coherence order is zero and its answers are the planned ones.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,223–241,407–429,494–537`;
`07-regular.tex:433–641`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b}

/-- The plan of a layer jet names the domains its request names. -/
theorem layerRequestPlan_requirements {Φ : LayerComplexPassage B} (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (Q : PacketRequest m n k b) :
    ((layerDispersal X C hC A word).plan Q).working.ordinaryDomainRequirements = Q.ordinaryDomainRequirements :=
  rfl

/-- **The bounds of a layer jet on its plan families have only cutoff sources and the cutoff control**: for every
re-evaluation of a covering seed with raw domains in the retained rooms, the planned column bounds of the jet have the
truncations of the plan, every ready column after the path start safe, only cutoff sources and the cross control.
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112,149–204`. -/
theorem layer_everyColumnControlled {Φ : LayerComplexPassage B} (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    EveryColumnControlled (layerDispersal X C hC A word) := by
  intro Q ι T rooms seed E' again window hdom
  let W := (layerRequestPlan X C hC A word Q).working
  have hO : W.Refines W := W.refines_refl
  have main : ∀ T' : ControlledPacketTests F b W ι, T' = T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl →
      ∀ seed' E'' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T'.test i),
      (∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T'.test i) (seed' i) (E'' i)) →
      PacketFamilyCoverage T' seed' →
      (∀ i sign α z, z ∈ (E'' i).domain sign α →
        ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧ z ∈ ((T'.test i).geometry.room sign' j).domain) →
      ∃ D' : DifferentiatedPacketBounds T' E'',
        (∀ t ht, (D'.transition t ht).truncation = (layerRequestPlan X C hC A word Q).truncation t ht) ∧
        (∀ l sign j t ht matchAt, (D'.background_transition l sign j t ht matchAt).truncation =
          (layerRequestPlan X C hC A word Q).backgroundTruncation l sign j t ht matchAt) ∧
        (∀ i u, (T'.test i).path.start < u → D'.threshold.Ready (T'.test i).path u →
          SafeColumn (E'' i) D'.threshold D'.constant u) ∧
        (∀ src : PacketSourceIndex D'.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
        CutoffFactorControl T' D' D'.threshold := by
    rintro T' rfl seed' E'' again' window' hdom'
    have covers : T.Covers (layerRequestPlan X C hC A word Q).comparisons := by
      intro e he
      change e ∈ ([] : List (RateExpression m)) at he
      simp at he
    obtain ⟨bounds, cross, cutoffs, every, truncations, backgrounds⟩ :=
      layer_overlayColumnBounds_planned X C hC A word Q W hO ι T covers rooms seed' E'' again' window' (by
        intro i sign α z hz
        obtain ⟨s, j, hj, hz⟩ := hdom' i sign α z hz
        exact ⟨s, j, hj, (T.test i).weaken_domain_subset (PacketRequest.frameOverlay_refines_right hO) hz⟩)
    exact ⟨bounds, truncations, backgrounds, every, cutoffs, NumericalChartFrameCrossControl.cutoffControl cross⟩
  exact main T (T.weaken_self _).symm seed E' again window hdom

/-- The answers of the lists of repetitions of a layer jet: its plans, planned again on fitted rooms.
Source: `03-separation.tex:91–112,132–147,1146–1162,1211–1254`; `04-calculus.tex:34–77,95–134,494–537`. -/
def layerListAnswers {Φ : LayerComplexPassage B} (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (V : ServedChart (layerCore X C hC A word)) :
    ListAnswers V (fun _ : Fin 1 => FrameAtom.context (layerCore X C hC A word))
      (fun _ => (layerDispersal X C hC A word).growthBound) :=
  plannedListAnswers (layer_everyColumnSafe X C hC A word) (layer_everyColumnControlled X C hC A word) V
    (fun _ _ h => layerRequestPlan_before X C hC A word h) 1
    (fun Q => ⟨(layerRequestPlan_jetOrder X C hC A word Q).trans_le (le_max_left _ _),
      (layerRequestPlan_taylorOrder_eq X C hC A word Q).le⟩)
    (layerRequestPlan_requirements X C hC A word) (fun _ _ _ => rfl)

/-- The one-member list of a layer jet, with the jet as its frame, has the law of a list over a served chart of the
layer core with a room service, read at its marks, with free terminal marks, pruned at its zero prefixes and with a
regime. Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,223–241,407–429`. -/
theorem layer_listedLaw {Φ : LayerComplexPassage B} (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (V : ServedChart (layerCore X C hC A word)) (near : Set (ComplexSpace n)) (service : RoomService V near)
    (backgroundMarks : ∀ l, TerminalMarksFree ((layerCore X C hC A word).backgroundAtlas l))
    (marks : TerminalMarksFree (layerCore X C hC A word).toPacketAtlas)
    (reads : ReadsAtMarks V.carrier V.mark (layerCore X C hC A word))
    (pruned : ZeroPrefixPruned (layerCore X C hC A word))
    (regime : PacketRegimeWitness (layerCore X C hC A word)) :
    ListedLaw (layerCore X C hC A word) (fun _ : Fin 1 => FrameAtom.context (layerCore X C hC A word)) :=
  ⟨V, near, 0,
    { service := service
      background_marks := backgroundMarks
      marks := fun _ => marks
      reads := ⟨reads, fun _ => reads⟩
      coherent := fun _ plan => layerCore_coherence X C hC A word plan
      answered := ⟨fun _ => (layerDispersal X C hC A word).growthBound,
        fun _ P Q same => (layerDispersal X C hC A word).growthBound_sameShape P Q same,
        ⟨layerListAnswers X C hC A word V⟩⟩
      inside := fun _ => subset_rfl
      zero_pruned := fun _ => pruned },
    service.rooms, ⟨regime⟩, 0, rfl⟩

#print axioms layerRequestPlan_requirements
#print axioms layer_everyColumnControlled
#print axioms layerListAnswers
#print axioms layer_listedLaw

end Hilbert16.CleanRoom.JointGrowth
