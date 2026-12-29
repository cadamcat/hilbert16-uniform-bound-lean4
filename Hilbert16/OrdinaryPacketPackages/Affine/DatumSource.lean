import Hilbert16.Blueprint.Elimination.PacketCharts
/-! # The core and datum used by affine packet transport -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The selected datum of a packet core, including for members of a joint frame. -/
structure AffineDatumSource (Tag : Type) {m k : ℕ} (F : FlagSignature m k)
    (n : ℕ) (b : Space n) where
  core : PacketCore Tag F n b
  data : PacketData core

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

end Hilbert16.OrdinaryPacketPackages
