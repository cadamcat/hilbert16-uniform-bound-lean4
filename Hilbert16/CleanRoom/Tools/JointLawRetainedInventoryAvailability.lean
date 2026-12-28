import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawRestorePreparedInventory
import Hilbert16.CleanRoom.Tools.JointLawRetainedInventoryState
import Hilbert16.CleanRoom.Tools.JointLawRetainedTransitionAvailability
import Hilbert16.InversePackets.ImplicitTrial.OriginalRawChildTail.Loss
/-! # Selected availability on the finite source inventory -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}

/-- The selected history stores the original state and exposes a finite
inventory with the original numerical controls. -/
structure RetainedInventoryHistory (V : PacketAvailability C plan) where
  native : V.History
  visible : PacketRequest m n k b
  paid : visible.Refines (V.state native).request
  controls : visible = visible.frameOverlay (V.state native).request

namespace RetainedInventoryHistory

variable {V : PacketAvailability C plan}

def state (h : RetainedInventoryHistory V) : PacketPathState C :=
  retainInventoryState (V.state h.native) h.paid h.controls

theorem nativeLater (h : RetainedInventoryHistory V) {R : PacketRequest m n k b}
    (later : LaterRequestExtension h.visible R) :
    LaterRequestExtension (V.state h.native).request
      (restorePreparedInventory (V.state h.native).request R) :=
  restorePreparedInventory_later h.paid h.controls later

end RetainedInventoryHistory

end Hilbert16.CleanRoom.JointGrowth
