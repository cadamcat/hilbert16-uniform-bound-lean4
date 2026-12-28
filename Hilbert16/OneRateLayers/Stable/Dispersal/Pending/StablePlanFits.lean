import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
import Hilbert16.Retest.FormalArray
/-! # Room fit of the stable plans -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.OrdinaryPacketPackages

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The plan of a later request whose room lies in that of a stable plan and fits it there adds
nothing that this room does not fit. Source: 03-separation.tex:91–112,1146–1162. -/
theorem stableRequestPlan_fits (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R₀ R' : PacketRequest m n k b)
    (h : LaterRequestExtension (stableRequestPlan X C hC A word R₀).working R')
    (hsub : R'.ordinary.larger ⊆ (stableRequestPlan X C hC A word R₀).working.ordinary.larger)
    (hfits : OrdinaryRoomFits (stableCore X C hC A word)
      ((stableRequestPlan X C hC A word R₀).working.withRoom R'.ordinary) R') :
    OrdinaryRoomFits (stableCore X C hC A word)
      ((stableRequestPlan X C hC A word R₀).working.withRoom R'.ordinary)
      (stableRequestPlan X C hC A word R').working := by
  refine ⟨?_, ?_, ?_⟩
  · intro sign α terminal fresh
    exact hfits.1 sign α terminal
      (newTerminalLabel_of_sourcePlan (stableCore X C hC A word) R₀ R' sign α terminal fresh)
  · intro U named fresh
    exact hfits.2.1 U named fresh
  · intro U newlyListed
    rcases newlyListed with ⟨t, -, -, mem⟩ | ⟨x, -, -, mem⟩ | ⟨u, -, -, mem⟩ <;>
      (change U ∈ ([] : List (Set (ComplexSpace n))) at mem; simp at mem)

end Hilbert16.OneRateLayers
