import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Retention of a fitted ordinary room under preparation -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A preparation retains a fitted test room contained in the later input room.
The two containments refer to the actual test room, so the input rooms need not
be equal. This is a property of a specified preparation, supplied separately
from its room-fit transport.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
def PreparationKeepsFittedRoomsIn (Q : PacketCore Tag F n b)
    (prep : PacketRequest m n k b → PacketRequest m n k b) : Prop :=
  ∀ K L O : PacketRequest m n k b, K.Refines L →
    O.ordinary.smaller ⊆ L.ordinary.smaller →
    O.ordinary.larger ⊆ L.ordinary.larger →
    OrdinaryRoomFits Q (K.overlay O) L → (prep K).Refines O →
      O.ordinary.smaller ⊆ (prep L).ordinary.smaller ∧
      O.ordinary.larger ⊆ (prep L).ordinary.larger

end Hilbert16.Blueprint
