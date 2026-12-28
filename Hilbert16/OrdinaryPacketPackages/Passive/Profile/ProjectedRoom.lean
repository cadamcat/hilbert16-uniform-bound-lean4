import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ProjectedRoomFacts
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Set
open scoped Topology

/-- The actual smaller and larger ordinary sets projected to the source
coordinates, with their original positive slack.
Source: 04-calculus.tex:46–77,1089–1144. -/
def passiveProjectedRoom
    {n q : ℕ} {b : Space n} (r : Space q)
    (O : OrdinaryRoom (n + q) (Fin.append b r)) : OrdinaryRoom n b :=
  roomOfFacts
    (passiveOrdinaryProjection (𝕜 := ℂ) n q '' O.smaller)
    (passiveOrdinaryProjection (𝕜 := ℂ) n q '' O.larger) O.slack
    (passiveProjectedRoom_facts r O)

end Hilbert16.OrdinaryPacketPackages
