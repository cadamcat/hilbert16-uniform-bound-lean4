import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
import Hilbert16.Retest.FormalArray
/-! # Room fit of the charge-chart plans -/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.OrdinaryPacketPackages

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedChargeChart

variable (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)

/-- The plan of a later request whose room lies in that of a charge-chart plan and fits it there
adds nothing that this room does not fit. Source: 03-separation.tex:91–112,1146–1162. -/
theorem plan_fits (R₀ R' : PacketRequest m n k b)
    (h : LaterRequestExtension (X.plan array R₀).working R')
    (hsub : R'.ordinary.larger ⊆ (X.plan array R₀).working.ordinary.larger)
    (hfits : OrdinaryRoomFits ((X.jet array).toCore X.nodes_pos)
      ((X.plan array R₀).working.withRoom R'.ordinary) R') :
    OrdinaryRoomFits ((X.jet array).toCore X.nodes_pos)
      ((X.plan array R₀).working.withRoom R'.ordinary) (X.plan array R').working := by
  refine ⟨?_, ?_, ?_⟩
  · intro sign α terminal fresh
    exact hfits.1 sign α terminal
      (newTerminalLabel_of_sourcePlan ((X.jet array).toCore X.nodes_pos) R₀ R' sign α terminal fresh)
  · intro U named fresh
    exact hfits.2.1 U named fresh
  · intro U newlyListed
    rcases newlyListed with ⟨t, -, -, mem⟩ | ⟨x, -, -, mem⟩ | ⟨u, -, -, mem⟩ <;>
      (change U ∈ ([] : List (Set (ComplexSpace n))) at mem; simp at mem)

end MixedChargeChart

end Hilbert16.MixedLayers

#print axioms Hilbert16.MixedLayers.MixedChargeChart.plan_fits
