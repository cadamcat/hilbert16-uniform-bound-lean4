import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomBounds
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomTests
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

/-- An existing selected finite state with a smaller actual ordinary room.
The actual values are retained, and the two room inclusions keep later
requests eligible for the original history's continuation.
Source: 03-separation.tex:91–112;04-calculus.tex:46–77,101–158. -/
structure PassiveActualRoomHistory
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) where
  old : V.History
  ordinary : OrdinaryRoom n b
  smaller : ordinary.smaller ⊆ (V.state old).request.ordinary.smaller
  larger : ordinary.larger ⊆ (V.state old).request.ordinary.larger
  values : ∀ u sign j z, z ∈ (((V.state old).family.test u).geometry.room sign j).domain →
    ((V.state old).family.test u).ordinary.value z ∈ ordinary.larger

namespace PassiveActualRoomHistory
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}
  {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
  {V : PacketAvailability C plan}

/-- The same finite state at its chosen actual ordinary room.
Source: 03-separation.tex:91–112;04-calculus.tex:46–77,101–158. -/
def state (h : PassiveActualRoomHistory V) : PacketPathState C where
  request := (V.state h.old).request.withRoom h.ordinary
  family := passiveFamilyWithOrdinaryRoom (V.state h.old).family h.ordinary h.values
  evaluation := fun u => passiveEvaluationWithOrdinaryRoom h.ordinary (h.values u)
    ((V.state h.old).evaluation u)
  bounds := passiveBoundsWithOrdinaryRoom h.ordinary h.values (V.state h.old).bounds

/-- Retain an original history with its original ordinary room.
Source: 03-separation.tex:91–112;04-calculus.tex:46–77. -/
def ofOriginal (h : V.History) : PassiveActualRoomHistory V where
  old := h
  ordinary := (V.state h).request.ordinary
  smaller := Set.Subset.rfl
  larger := Set.Subset.rfl
  values := fun u sign j z hz => (((V.state h).family.test u).room_ordinary_range hz).2

end PassiveActualRoomHistory

end Hilbert16.OrdinaryPacketPackages
