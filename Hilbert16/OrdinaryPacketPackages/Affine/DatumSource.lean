import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
/-! # The core and datum used by affine packet transport -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The selected datum of a packet core, including for members of a joint frame. -/
structure AffineDatumSource (Tag : Type) {m k : ℕ} (F : FlagSignature m k)
    (n : ℕ) (b : Space n) where
  core : PacketCore Tag F n b
  data : PacketData core

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

def AffineDatumSource.ofReal (P : RealPacketField Tag F n b) : AffineDatumSource Tag F n b :=
  ⟨P.core, P.data⟩

end Hilbert16.OrdinaryPacketPackages
