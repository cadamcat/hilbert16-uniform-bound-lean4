import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.RestrictedCoreSourceLoss
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.OrdinaryPacketPackages.Restriction.UniformBounds
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
namespace ProductRoom
open Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} (D : ProductRoom C)
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Differentiated bounds of the old core are those of the restricted core. -/
def toDifferentiatedBounds (B : DifferentiatedPacketBounds A E) :
    DifferentiatedPacketBounds A (fun i => D.toEval (E i)) where
  toUniformPacketBounds := D.toUniformBounds B.toUniformPacketBounds
  fixedSourceLossData := D.toFixedSourceLossData B
  sourceLossEvent := D.toSourceLossEvent B
  background_transition l sign j t ht hm :=
    D.toBackgroundTransition (B.background_transition l sign j t ht hm)
  background_label_transition l sign j α t ht hα hreq :=
    D.toBackgroundLabelTransition (B.background_label_transition l sign j α t ht hα hreq)
  differentiated_background_join := B.differentiated_background_join

/-- Label growth of the old core is label growth of the restricted core. -/
theorem toLabelGrowth {L : PacketRequest m n k b} {K : ℝ} (h : PacketLabelGrowth A E L K) :
    PacketLabelGrowth A (fun i => D.toEval (E i)) L K := by
  obtain ⟨H, hH, hg⟩ := h
  exact ⟨H, hH, ⟨hg.raw_growth, hg.side_growth, hg.background_raw_growth,
    hg.background_raw_side⟩⟩

end ProductRoom

end Hilbert16.OrdinaryPacketPackages
