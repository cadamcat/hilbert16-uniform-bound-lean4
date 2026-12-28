import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.SourceLoss.RoomSeparation
import Hilbert16.OneRateLayers.Pending.SourceLoss.ScaleLossAllRooms
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.SourceLoss.ScaleLoss
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # Eventual logarithmic losses of stable cutoff sources -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- A common room-separation threshold extends retained-room scale losses to every containing room.
The separation cut is fixed on the family before the numerical loss level.
Source: `02-flags.tex:581–634`; `07-regular.tex:518–524`; `04-calculus.tex:455–489`. -/
theorem stable_scale_loss_all_rooms_eventually (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun K H =>
      ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
        (stableRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        stableLabelPrefix X C A word sign j α → j.val ≤ stableInverseIndex A →
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ∀ (sign' : Bool) (j' l : Fin m), j' ≤ l →
            z ∈ ((T.test i).geometry.room sign' j').domain →
              |(((T.test i).geometry.determination sign' j').scale l z).re| +
                logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
                  δ * ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖ + K := by
  obtain ⟨K₀, H₀, hH₀, htail⟩ :=
    stable_scale_loss_eventually X C hC A word R' T seed E' hE hrooms δ hδ
  obtain ⟨Hsep, hHsep, hsep⟩ := chart_roomSeparation (stableChartExtension A) T hrooms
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
    have hlead : (stableLeadNode A).val ≤ j'.val := by
      have h := hprefix.2.2
      omega
    exact htail K H hK hsource i sign j α hα hprefix hinv z hz hr sign' j' l hlead hjl hz'

end Hilbert16.OneRateLayers
