import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.SharpSourceLoss
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.OrdinaryPacketPackages.Sharp.DifferentiatedData
import Hilbert16.OrdinaryPacketPackages.Sharp.Uniform
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {t₀ : Tag} {e : Fin (n + k)}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The differentiated bounds of the old family on the sharp core. -/
def sharpDifferentiatedBounds (DB : DifferentiatedPacketBounds A E) :
    DifferentiatedPacketBounds A (fun i => sharpEvaluation (t₀ := t₀) (e := e) (E i)) where
  toUniformPacketBounds := sharpUniformBounds DB.toUniformPacketBounds
  fixedSourceLossData := sharpFixedSourceLossData DB
  sourceLossEvent := sharpSourceLossEvent DB
  background_transition l sign j t ht hm :=
    sharpBackgroundTransition (DB.background_transition l sign j t ht hm)
  background_label_transition l sign j α t ht hα hl :=
    sharpBackgroundLabelTransition (DB.background_label_transition l sign j α t ht hα hl)
  differentiated_background_join := DB.differentiated_background_join

end Hilbert16.OrdinaryPacketPackages
