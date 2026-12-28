import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparedRoomFit
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Fitted-room retention from a room-only preparation -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Changing the ordinary room of a request changes only the ordinary room of its preparation.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
def PreparationRoomOnly (prep : PacketRequest m n k b → PacketRequest m n k b) : Prop :=
  ∀ (R : PacketRequest m n k b) (O : OrdinaryRoom n b),
    ∃ O' : OrdinaryRoom n b, prep (R.withRoom O) = (prep R).withRoom O'

/-- A preparation with one room map changes only the room. -/
theorem PreparationRoomSplit.roomOnly {prep : PacketRequest m n k b → PacketRequest m n k b}
    (split : PreparationRoomSplit prep) : PreparationRoomOnly prep :=
  fun R O => split.elim fun ρ same => ⟨ρ O, same R O⟩

/-- A room-only preparation retains every room already contained in its output.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
Unpack the split as `ρ, hρ`. Apply `hρ` to each request on its own room;
`X.withRoom X.ordinary = X` identifies the prepared ordinary rooms with `ρ`.
Equal input rooms therefore give equal prepared rooms. Transport the two
room inclusions from `(prep K).Refines O` through that equality. -/
theorem preparationKeepsFittedRooms_of_split (Q : PacketCore Tag F n b)
    (prep : PacketRequest m n k b → PacketRequest m n k b)
    (hsplit : PreparationRoomSplit prep) : PreparationKeepsFittedRooms Q prep := by
  unfold PreparationKeepsFittedRooms
  unfold PreparationRoomSplit at hsplit
  obtain ⟨ρ, hρ⟩ := hsplit
  intro K L O _ hord _ href
  -- Preparing a request on its own room is the request, so the prepared room is `ρ` of the input room.
  have hprep (R : PacketRequest m n k b) : (prep R).ordinary = ρ R.ordinary := by
    exact congrArg PacketRequest.ordinary (hρ R R.ordinary)
  have hrooms : (prep K).ordinary = (prep L).ordinary := by
    rw [hprep K, hprep L, hord]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsmaller, hlarger, _⟩ := href
  rw [hrooms] at hsmaller hlarger
  exact ⟨hsmaller, hlarger⟩

end Hilbert16.Blueprint
