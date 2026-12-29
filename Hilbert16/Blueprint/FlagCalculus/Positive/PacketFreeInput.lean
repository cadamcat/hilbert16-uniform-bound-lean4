import Hilbert16.Blueprint.FlagCalculus.PrefixLimits

/-!
# `packetFreeInput`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Positive`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

def packetFreeInput (x : Space (n + k)) : Space k := fun j => x (Fin.natAdd n j)
