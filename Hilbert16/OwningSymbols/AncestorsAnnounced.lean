import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
/-! # Announced prefixes of later requests -/

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- The restriction of a deeper label to the band entering a held join. -/
def enteringPrefix (j : Fin m) (l : PacketLabel m) (deeper : j.val + 1 < l.1.val) :
    PacketLabel m :=
  ⟨⟨j.val + 1, deeper.trans l.1.isLt⟩, fun i => l.2 ⟨i.val, i.isLt.trans deeper⟩⟩

end Hilbert16.OwningSymbols
