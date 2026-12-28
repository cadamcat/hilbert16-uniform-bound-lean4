import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FittedRoomRetention
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Evaluate
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.RequestRooms
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Set
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `coordinatePrepare R` has the room `ballRoom R.ordinary 1 one_pos`: the smaller box
meets `ball germ 1`, the larger box `ball germ 2` (`coordinatePrepare`, `requestWithRoom`,
`ballRoom`). From `(coordinatePrepare K).Refines O` (room conjuncts) the smaller box of `O` lies in
`ball germ 1` and the larger in `ball germ 2`; `RoomContained O L` puts them in the boxes of `L`.
So both lie in the intersections, the boxes of `coordinatePrepare L`. The fit is not used.
source: 03-separation.tex:91–112; 04-calculus.tex:46–77,210–285.
constants: none. -/
/-- The coordinate preparation keeps every comparison room already inside the later input room and
inside its earlier preparation: it cuts both rooms by the same ball.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,210–285. -/
theorem coordinatePrepare_fittedRoomRetention (Q : PacketCore Tag F n b) :
    FittedRoomRetention Q (coordinatePrepare (m := m) (n := n) (k := k) (b := b)) := by
  intro K L O _hKL hOL _hfit href
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hOSmall, hOLarge, _⟩ := href
  exact ⟨fun x hx => ⟨hOL.1 hx, (hOSmall hx).2⟩, fun x hx => ⟨hOL.2 hx, (hOLarge hx).2⟩⟩

end Hilbert16.OrdinaryPacketPackages
