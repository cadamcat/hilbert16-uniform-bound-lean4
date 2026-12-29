import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparedRoomFit
/-! # Fitted-room retention from a room-only preparation -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Changing the ordinary room of a request changes only the ordinary room of its preparation.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
def PreparationRoomOnly (prep : PacketRequest m n k b → PacketRequest m n k b) : Prop :=
  ∀ (R : PacketRequest m n k b) (O : OrdinaryRoom n b),
    ∃ O' : OrdinaryRoom n b, prep (R.withRoom O) = (prep R).withRoom O'

end Hilbert16.Blueprint
