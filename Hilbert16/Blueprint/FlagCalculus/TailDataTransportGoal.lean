import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Quantitative tails depend on their actual trees and raw functions -/

namespace Hilbert16.Blueprint

/-- Copying an actual tail tree and all its raw functions preserves the
full quantitative data on the same old packet chart. No equality of
independent ordinary coefficient representatives is needed.
Source: 04-calculus.tex:101–127,141–158,1006–1105. -/
def LaterTailDataTransportStatement : Prop :=
  ∀ (Tag : Type) (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (C : PacketCore Tag F n b) (start : Fin (m + 1))
    (V W : LaterTailAtlas Tag F n b start),
    V.tree = W.tree → V.raw = W.raw → LaterTailData C V →
      Nonempty (LaterTailData C W)

end Hilbert16.Blueprint
