import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomHistories
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}
  {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
  {V : PacketAvailability C plan}

/-- Changing only the ordinary room carries the held demands to the original state. -/
theorem passiveActualRoom_baseHeldDemands (h : PassiveActualRoomHistory V)
    (R' : PacketRequest m n k b) (kept : HeldDemandsKept h.state.request R') :
    HeldDemandsKept (V.state h.old).request R' :=
  ⟨kept.words, ⟨kept.items.labels, kept.items.uses, kept.items.normalizations,
    kept.items.transitions, kept.items.earlierTransitions⟩, kept.entries⟩

/-- The original continuation remains compatible with the chosen actual
room. Source: 03-separation.tex:91–112;04-calculus.tex:101–158. -/
/- Read the original availability's compatible and requested fields.
Copy the non-room clauses of compatible. For the two room inclusions,
compose requested's room inclusions with those of the supplied later request.
Retained joins, buffers, windows and normalization guards are unchanged. -/
theorem passiveActualRoom_nextCompatible (h : PassiveActualRoomHistory V)
    (R' : PacketRequest m n k b) (later : LaterRequestExtension h.state.request R')
    (baseLater : LaterRequestExtension (V.state h.old).request R')
    (kept : HeldDemandsKept (V.state h.old).request R') :
    LaterRequestExtension h.state.request (V.state (V.next h.old R' baseLater kept)).request := by
  obtain ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, _, _, c14⟩, g1, g2, g3, g4, g5⟩ :=
    V.compatible h.old R' baseLater kept
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, req12, req13, _⟩ :=
    V.requested h.old R' baseLater kept
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, lat12, lat13, _⟩, _⟩ :=
    later
  exact ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, req12.trans lat12, req13.trans lat13, c14⟩,
    g1, g2, g3, g4, g5⟩

#print axioms passiveActualRoom_nextCompatible

end Hilbert16.OrdinaryPacketPackages
