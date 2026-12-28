import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteFamilyTargets
import Hilbert16.CleanRoom.Tools.JointLawReadOnCommonSubrooms
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
/-! # Exact member replies on common retained subrooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Filter Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The selected common rooms retain the original independent tests and
contours. They may take later starts and narrower owner regions.
Source: 03-separation.tex:91–112,142–172; 04-calculus.tex:46–77,95–158. -/
structure RetainedReplyRoom (A B : ControlledPacketTests F b R ι) : Prop
    extends RoomComparisonReadback A B where
  path : ∀ i, (B.test i).path = (A.test i).path
  ordinary : ∀ i, (B.test i).ordinary = (A.test i).ordinary
  sideWeight : ∀ i, (B.test i).geometry.sideWeight = (A.test i).geometry.sideWeight
  sidePower : ∀ i, (B.test i).geometry.sidePower = (A.test i).geometry.sidePower
  epsilon : ∀ i, (B.test i).geometry.epsilon = (A.test i).geometry.epsilon
  contours : ∀ i sign j u,
    ((B.test i).geometry.room sign j).good u = ((A.test i).geometry.room sign j).good u ∧
    ((B.test i).geometry.room sign j).side u = ((A.test i).geometry.room sign j).side u
  defining : ∀ i, (B.test i).geometry.sideDefining = (A.test i).geometry.sideDefining

end Hilbert16.CleanRoom.JointGrowth
