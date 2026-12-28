import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawReplyStartTransfer
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.RequestRooms.AngularRooms
/-! # Angular admission after prescribed later starts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint
open private logarithm_of_same_determination from Hilbert16.CleanRoom.Tools.JointLawReplyStartTransfer

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Later starts keep the comparison threshold and the logarithm on each
narrowed open band. Source: 02-flags.tex:581–630; 03-separation.tex:91–112. -/
theorem roomComparisonReadback_of_startRestriction {A B : ControlledPacketTests F b R ι} {s a : ι → ℝ}
    (cut : ∀ i, PacketTestStartRestriction (A.test i) (B.test i) (s i) (a i))
    (threshold : B.threshold = A.threshold) : RoomComparisonReadback A B := by
  refine ⟨threshold, ?_, ?_, fun i => (cut i).sidePower.le⟩
  · intro i sign j z here
    rw [(cut i).domains sign j] at here
    exact here.1
  · intro i sign j z _
    exact logarithm_of_same_determination (cut i).path (cut i).determination sign j z

#print axioms roomComparisonReadback_of_startRestriction
end Hilbert16.CleanRoom.JointGrowth
