import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
import Hilbert16.Retest.FormalArray
/-! # Room fit of the layer plans -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.OrdinaryPacketPackages

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The plan of a later request whose room lies in that of a layer plan and fits it there adds
nothing that this room does not fit. Source: 03-separation.tex:91–112,1146–1162. -/
theorem layerRequestPlan_fits (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R₀ R' : PacketRequest m n k b)
    (h : LaterRequestExtension (layerRequestPlan X C hC A word R₀).working R')
    (hsub : R'.ordinary.larger ⊆ (layerRequestPlan X C hC A word R₀).working.ordinary.larger)
    (hfits : OrdinaryRoomFits (layerCore X C hC A word)
      ((layerRequestPlan X C hC A word R₀).working.withRoom R'.ordinary) R') :
    OrdinaryRoomFits (layerCore X C hC A word)
      ((layerRequestPlan X C hC A word R₀).working.withRoom R'.ordinary)
      (layerRequestPlan X C hC A word R').working := by
  refine ⟨?_, ?_, ?_⟩
  · intro sign α terminal fresh
    exact hfits.1 sign α terminal
      (newTerminalLabel_of_sourcePlan (layerCore X C hC A word) R₀ R' sign α terminal fresh)
  · intro U hU hnot
    exact hfits.2.1 U hU hnot
  · intro U hU
    exfalso
    unfold PacketRequest.NewItemDomain at hU
    rcases hU with ⟨t, -, -, hU⟩ | ⟨x, -, -, hU⟩ | ⟨u, -, -, hU⟩
    · have h0 : (layerCore X C hC A word).transitionDomains t = [] := rfl
      rw [h0] at hU
      simp at hU
    · have h0 : (layerCore X C hC A word).labelDomains x = [] := rfl
      rw [h0] at hU
      simp at hU
    · have h0 : (layerCore X C hC A word).useDomains u = [] := rfl
      rw [h0] at hU
      simp at hU

end Hilbert16.OneRateLayers
