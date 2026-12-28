import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `PrecedingFringeUse`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Cleanup`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- A raw child is used on its preceding owning fringe. -/
def PrecedingFringeUse (u : PacketDomainUse m) : Prop :=
  u.backgroundNode = none ∧ u.region = .fringe ∧ u.label.1.val = u.owner.val + 1
