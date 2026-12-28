import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Evaluate
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.PreparationRooms.Kept
/-! # Fitted-room retention by the ordinary coordinate preparation -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. The smaller and larger boxes of coordinatePrepare R are
R.ordinary.smaller intersected with the radius-one ball and R.ordinary.larger
intersected with the radius-two ball. Given K,L,O in the kept-room clause,
the room components of (coordinatePrepare K).Refines O put both boxes of O
in those same fixed balls. The two supplied containments put them in the
corresponding boxes of L. Pair these memberships. No fit or radius choice
is needed for this fixed preparation.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,210–285.
Constants: the existing fixed radius one, chosen before requests. -/
/-- The actual coordinate preparation retains every supplied fitted room.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,210–285. -/
theorem coordinatePrepare_keepsIn (P : RealPacketField Tag F n b) (j : Fin n) :
    PreparationKeepsFittedRoomsIn (coordinateCore P j) coordinatePrepare := by
  intro K L O _hKL hSmall hLarge _hfit href
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hOSmall, hOLarge, _⟩ := href
  exact ⟨fun x hx => ⟨hSmall hx, (hOSmall hx).2⟩, fun x hx => ⟨hLarge hx, (hOLarge hx).2⟩⟩

end Hilbert16.OrdinaryPacketPackages
