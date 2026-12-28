import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems

/-!
# `completePacketLabel`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Cleanup`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Complete a prefix by zero coordinates, solely to state that all earlier
subtrees vanish. No infinite lexicographic initial segment is truncated. -/
def completePacketLabel (α : PacketLabel m) : Space m :=
  fun i => if h : i.val < α.1.val then α.2 ⟨i.val, h⟩ else 0
