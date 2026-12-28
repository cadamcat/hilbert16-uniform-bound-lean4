import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Comparison readback on fitted angular rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {ι : Type}
  {R S U : PacketRequest m n k b}

/-- Fits of existing rooms keep the family comparison list and the own-band
logarithms on the retained domains, and they do not raise the side powers. This is the data needed to read the
native forward thresholds and horizontal phase on the fitted family.
Source: 02-flags.tex:352–364,581–630; 03-separation.tex:91–112,142–147,1335–1374. -/
structure RoomComparisonReadback (A : ControlledPacketTests F b R ι)
    (B : ControlledPacketTests F b S ι) : Prop where
  threshold : B.threshold = A.threshold
  domains : ∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain
  logarithm : ∀ i sign j z, z ∈ ((B.test i).geometry.room sign j).domain →
    ((B.test i).geometry.determination sign j).logarithm j z = ((A.test i).geometry.determination sign j).logarithm j z
  side_power : ∀ i, (B.test i).geometry.sidePower ≤ (A.test i).geometry.sidePower

theorem RoomComparisonReadback.trans {A : ControlledPacketTests F b R ι}
    {B : ControlledPacketTests F b S ι} {T : ControlledPacketTests F b U ι}
    (hAB : RoomComparisonReadback A B) (hBT : RoomComparisonReadback B T) : RoomComparisonReadback A T :=
  ⟨hBT.threshold.trans hAB.threshold, fun i sign j => (hBT.domains i sign j).trans (hAB.domains i sign j),
    fun i sign j z here => (hBT.logarithm i sign j z here).trans (hAB.logarithm i sign j z (hBT.domains i sign j here)),
    fun i => (hBT.side_power i).trans (hAB.side_power i)⟩

#print axioms RoomComparisonReadback.trans

end Hilbert16.CleanRoom.JointGrowth
