import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Containment of fitted comparison rooms under preparation -/

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Both ordinary boxes of a comparison request lie in the corresponding
input boxes. Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
def RoomContained (O L : PacketRequest m n k b) : Prop :=
  O.ordinary.smaller ⊆ L.ordinary.smaller ∧
    O.ordinary.larger ⊆ L.ordinary.larger

/-- A preparation retains a comparison room already inside the later input
room when the new item domains fit it and the earlier preparation contains it.
The later prepared room may depend on its own finite list of items.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
def FittedRoomRetention (Q : PacketCore Tag F n b)
    (prep : PacketRequest m n k b → PacketRequest m n k b) : Prop :=
  ∀ K L O : PacketRequest m n k b,
    K.Refines L → RoomContained O L →
    OrdinaryRoomFits Q (K.overlay O) L → (prep K).Refines O →
      RoomContained O (prep L)

end Hilbert16.Blueprint
