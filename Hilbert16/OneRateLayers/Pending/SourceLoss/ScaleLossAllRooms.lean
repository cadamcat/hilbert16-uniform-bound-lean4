import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.SourceLoss.RoomSeparation
import Hilbert16.OneRateLayers.Pending.SourceLoss.ScaleLoss
/-! # Eventual logarithmic losses of regular cutoff sources -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- A common room-separation threshold extends retained-room scale losses to every containing room.
The separation cut is fixed on the family before the numerical loss level.
Source: `02-flags.tex:581–634`; `07-regular.tex:518–524`; `04-calculus.tex:455–489`. -/
theorem layer_scale_loss_all_rooms_eventually (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun K H =>
      ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        layerLabelPrefix X C A word sign j α → j.val ≤ layerInverseIndex A →
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ∀ (sign' : Bool) (j' l : Fin m), j' ≤ l →
            z ∈ ((T.test i).geometry.room sign' j').domain →
              |(((T.test i).geometry.determination sign' j').scale l z).re| +
                logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
                  δ * ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖ + K := by
  obtain ⟨K₀, H₀, hH₀, htail⟩ :=
    layer_scale_loss_eventually X C hC A word R' T seed E' hE hrooms δ hδ
  obtain ⟨Hsep, hHsep, hsep⟩ := chart_roomSeparation (layerChartExtension A) T hrooms
  refine ⟨K₀, ⟨H₀.comparisons ++ Hsep.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₀ e he
    · exact hHsep e he
  · intro K H hK hH
    have hsource : ∀ e ∈ H₀.comparisons, e ∈ H.comparisons :=
      fun e he => hH e (List.mem_append.mpr (Or.inl he))
    have hsepkeep : ∀ e ∈ Hsep.comparisons, e ∈ H.comparisons :=
      fun e he => hH e (List.mem_append.mpr (Or.inr he))
    intro i sign j α hα hprefix hinv z hz hr sign' j' l hjl hz'
    have hj : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hprefix.2.2
    have hindex := (hsep H hsepkeep i sign sign' j j' hj z hz hz' hr).2
    have hlead : (layerLeadNode A).val ≤ j'.val := by
      have h := hprefix.2.2
      omega
    exact htail K H hK hsource i sign j α hα hprefix hinv z hz hr sign' j' l hlead hjl hz'

end Hilbert16.OneRateLayers
