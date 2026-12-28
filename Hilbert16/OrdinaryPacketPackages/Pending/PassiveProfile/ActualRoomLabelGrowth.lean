import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomTests
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

/-- The copied angular domains and actual jets retain growth at precisely
its original numerical constant and threshold.
Source: 03-separation.tex:93–103;04-calculus.tex:288–304. -/
/- Copy all four PacketLabelGrowthAt fields. The given label request,
constant and threshold are unchanged; the room constructors copy every
input, jet and angular domain occurring in these estimates. -/
theorem passiveActualRoom_labelGrowthAt
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (O : OrdinaryRoom n b)
    (values : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (A.test i).ordinary.value z ∈ O.larger)
    (L : PacketRequest m n k b) (H : RateThreshold m) (K : ℝ)
    (growth : PacketLabelGrowthAt A E L H K) :
    PacketLabelGrowthAt (passiveFamilyWithOrdinaryRoom A O values)
      (fun i => passiveEvaluationWithOrdinaryRoom O (values i) (E i)) L H K := by
  exact {
    raw_growth := growth.raw_growth
    side_growth := growth.side_growth
    background_raw_growth := growth.background_raw_growth
    background_raw_side := growth.background_raw_side
  }

end Hilbert16.OrdinaryPacketPackages
