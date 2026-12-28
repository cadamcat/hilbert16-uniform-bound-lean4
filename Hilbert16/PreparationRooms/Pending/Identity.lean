import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PreparationRooms.Kept
/-! # Fitted-room retention by the identity preparation -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Introduce the three requests and the hypotheses of
`PreparationKeepsFittedRoomsIn`. For the identity preparation, the two
requested containments are exactly the two given containments in `L`.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
Constants: none. -/
/-- The identity preparation retains every supplied fitted room. -/
theorem PreparationKeepsFittedRoomsIn.identity (Q : PacketCore Tag F n b) :
    PreparationKeepsFittedRoomsIn Q id := by
  intro K L O _hKL hsmaller hlarger _hfit _href
  exact ⟨hsmaller, hlarger⟩

end Hilbert16.Blueprint
