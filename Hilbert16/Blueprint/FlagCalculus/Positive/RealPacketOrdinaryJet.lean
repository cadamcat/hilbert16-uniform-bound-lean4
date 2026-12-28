import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.Systems

/-!
# `realPacketOrdinaryJet`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Positive`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The ordinary derivative is taken before substituting any graph. -/
def realPacketOrdinaryJet (f : Space (n + k) → ℝ) (order : ℕ) (x : Space (n + k)) :=
  iteratedFDeriv ℝ order (fun t => f (Fin.append t (packetFreeInput x))) (packetOrdinaryInput x)
