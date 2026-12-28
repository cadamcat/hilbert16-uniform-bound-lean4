import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
/-! # Exact retained history joins of a selected finite plan -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}

/-- Putting the selected tests on their own ordinary box changes only the
recorded join inventory, not any of the actual tested values. -/
def familyOwnRoomRange (A : ControlledPacketTests F b Q ι) : PacketFamilyOrdinaryRange A Q.ordinary :=
  PacketFamilyOrdinaryRange.of_box_subset A Q.ordinary Subset.rfl

end Hilbert16.CleanRoom.JointGrowth
