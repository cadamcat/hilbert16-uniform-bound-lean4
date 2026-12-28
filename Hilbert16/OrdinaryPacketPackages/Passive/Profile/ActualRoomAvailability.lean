import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomHistories
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ActualRoomBaseExtension
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ActualRoomNextCompatible
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}
  {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
  {V : PacketAvailability C plan}

/-- Close actual finite histories under smaller ordinary rooms containing
all current angular values. Continuations use the original availability on
the same paths; no new ordinary path is assumed to continue.
Source: 03-separation.tex:91–112;04-calculus.tex:46–77,101–158. -/
def passiveActualRoomAvailability (V : PacketAvailability C plan) : PacketAvailability C plan where
  History := PassiveActualRoomHistory V
  state := PassiveActualRoomHistory.state
  free_rules := fun h => V.free_rules h.old
  next := fun h R' later kept => PassiveActualRoomHistory.ofOriginal
    (V.next h.old R' (passiveActualRoom_baseExtension h R' later) (passiveActualRoom_baseHeldDemands h R' kept))
  requested := fun h R' later kept =>
    V.requested h.old R' (passiveActualRoom_baseExtension h R' later) (passiveActualRoom_baseHeldDemands h R' kept)
  compatible := fun h R' later kept =>
    passiveActualRoom_nextCompatible h R' later (passiveActualRoom_baseExtension h R' later) (passiveActualRoom_baseHeldDemands h R' kept)
  initial_joins := V.initial_joins
  extension_joins := fun h R' later kept =>
    V.extension_joins h.old R' (passiveActualRoom_baseExtension h R' later) (passiveActualRoom_baseHeldDemands h R' kept)
  clock_expression := fun h => V.clock_expression h.old
  gap_expressions := fun h => V.gap_expressions h.old
  same_path := fun h R' later kept =>
    V.same_path h.old R' (passiveActualRoom_baseExtension h R' later) (passiveActualRoom_baseHeldDemands h R' kept)
  anchor := fun h R' later kept => V.anchor h.old R' (passiveActualRoom_baseExtension h R' later) (passiveActualRoom_baseHeldDemands h R' kept)
  lifts := fun h R' later kept => V.lifts h.old R' (passiveActualRoom_baseExtension h R' later) (passiveActualRoom_baseHeldDemands h R' kept)
  joins := fun h R' later kept => V.joins h.old R' (passiveActualRoom_baseExtension h R' later) (passiveActualRoom_baseHeldDemands h R' kept)
  join_collars := fun h R' later kept =>
    V.join_collars h.old R' (passiveActualRoom_baseExtension h R' later) (passiveActualRoom_baseHeldDemands h R' kept)
  collar_window := fun h R' later kept =>
    V.collar_window h.old R' (passiveActualRoom_baseExtension h R' later) (passiveActualRoom_baseHeldDemands h R' kept)
  through_anchors := fun R T =>
    let ⟨I, history, hstate⟩ := V.through_anchors R T
    ⟨I, (fun q => PassiveActualRoomHistory.ofOriginal (history q)), hstate⟩

#print axioms passiveActualRoomAvailability

end Hilbert16.OrdinaryPacketPackages
