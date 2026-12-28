import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Bounds
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.DifferentiatedData
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Growth
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.OrdinaryPacketPackages.Pending.AffineSourceLoss
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n) {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The differentiated bounds pulled along the affine change, with fixed
normalization and join data and numerical loss tails on the pulled sources. -/
def pullDifferentiatedBounds (DB : DifferentiatedPacketBounds A E) :
    DifferentiatedPacketBounds (pullControlled b c L A) (fun i => pullEvaluation b c L (E i)) :=
  have hH : ∀ i u, (withLogFloor DB.threshold (logFloor A)).Ready (A.test i).path u →
      DB.threshold.Ready (A.test i).path u := fun _ _ h => (withLogFloor_ready h).1
  { pullUniformBounds b c L DB.toUniformPacketBounds with
    fixedSourceLossData := pullFixedSourceLossData b c L DB
    sourceLossEvent := pullSourceLossEvent b c L DB
    background_transition := fun l sign j t ht matchAt =>
      pullBackgroundTransition b c L (DB.background_transition l sign j t ht matchAt)
        DB.constant_positive hH
    background_label_transition := fun l sign j α t ht hα hl =>
      pullBackgroundLabelTransition b c L (DB.background_label_transition l sign j α t ht hα hl)
        DB.constant_positive hH
    differentiated_background_join := by
      intro i sign j h l word hw z hz hr
      change ‖expandJet L _ word z - expandJet L _ word z‖ ≤ _
      rw [expandJet_sub]
      exact norm_expandJet_le_pulled L _ hw z (Real.exp_pos _).le (fun σ hσ =>
        DB.differentiated_background_join i sign j h l _ (mem_derivatives_of_pull b c L hw hσ) z
          hz (hH i _ hr)) DB.constant_positive }

end Hilbert16.OrdinaryPacketPackages
