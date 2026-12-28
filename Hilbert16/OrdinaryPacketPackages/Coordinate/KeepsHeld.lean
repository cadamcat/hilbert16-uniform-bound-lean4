import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceHeldEntries
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Held demands of the coordinate and function source preparations

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Cutting the ordinary room of the coordinate source leaves its held items
and entering prefixes.
Source: 03-separation.tex:91–112,132–147,191–205; 04-calculus.tex:101–127,280–304. -/
theorem coordinateSource_keepsHeld_inRoom (C : PacketCore Tag F n b)
    (room : PacketRequest m n k b → OrdinaryRoom n b) :
    PreparationKeepsHeld C (fun R => requestWithRoom (coordinateSource R) (room R)) := by
  intro L R _ kept
  obtain ⟨_, items, entries⟩ := coordinateSource_heldDemandsKept kept
  exact ⟨⟨items.labels, items.uses, items.normalizations, items.transitions, items.earlierTransitions⟩, entries⟩

/-- The coordinate preparation keeps the held items and the entering prefixes.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,280–304. -/
theorem coordinatePrepare_keepsHeld (C : PacketCore Tag F n b) :
    PreparationKeepsHeld C (coordinatePrepare (m := m) (n := n) (k := k) (b := b)) :=
  coordinateSource_keepsHeld_inRoom C fun R => ballRoom R.ordinary 1 one_pos

#print axioms coordinateSource_keepsHeld_inRoom
#print axioms coordinatePrepare_keepsHeld

end Hilbert16.OrdinaryPacketPackages
