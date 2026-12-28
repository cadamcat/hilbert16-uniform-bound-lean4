import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawRestorePreparedInventory
import Hilbert16.CleanRoom.Tools.JointLawRetainReachedInventory
import Hilbert16.InversePackets.ImplicitTrial.OriginalRawChildTail.Loss
/-! # The finite state on its visible inventory -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- Read the state at a smaller finite list on the original backward
cut, keeping the native path, rooms, evaluation germs and bounds.
Source: 03-separation.tex:91–112,132–147,191–205;
04-calculus.tex:34–77,95–158. -/
def retainInventoryState (state : PacketPathState C)
    (paid : R.Refines state.request) (controls : R = R.frameOverlay state.request) :
    PacketPathState C := {
  request := R
  family := state.family.weaken paid (readOverlayControl controls PacketRequest.taylorOrder rfl)
  evaluation := fun i => (state.evaluation i).weaken paid
  bounds := Hilbert16.InversePackets.DifferentiatedPacketBounds.weaken state.bounds paid
    (readOverlayControl controls PacketRequest.taylorOrder rfl)
    (readOverlayControl controls PacketRequest.safeIntervalLength rfl)
    (readOverlayControl controls PacketRequest.collarWindowConstant rfl) }

#print axioms retainInventoryState
end Hilbert16.CleanRoom.JointGrowth
