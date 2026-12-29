import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantDeriv
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftVertical
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
/-! # Members of a frame dispersal on controlled chart families

Every member of a frame dispersal covers each controlled chart family of a planned request beyond
one threshold for the family. Since every datum of a controlled family is either a common constant
or a condition on one member, the tests with given common constants form one controlled family, so
one member threshold serves every family with those constants: it can be chosen once the constants
are fixed, before the members, their starts or their shifts.
Source: `04-calculus.tex:46–70,110–127`; `03-separation.tex:91–112`; `11-counting.tex:838–871`. -/

noncomputable section

namespace Hilbert16.RawPackets.FramePathSupply

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.RawPackets
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/-- The rooms of a test lie in the chart log regions of its path, and every member covers the test
beyond a threshold that is ready on its rooms. -/
def MemberReady (X : FrameDispersal E) {W : PacketRequest m n k b} (t : PacketTest F n b W) :
    Prop :=
  (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) ∧
  ∀ c : X.Member, ∃ H : RateThreshold m, ChartRawCovered (X.member c).toPacketAtlas t H ∧
    ∀ sign j z, z ∈ (t.geometry.room sign j).domain → H.Ready t.path z.re

/-- Member readiness depends on the test only. -/
theorem MemberReady.of_heq (X : FrameDispersal E) {W W' : PacketRequest m n k b}
    (hW : W = W') {t : PacketTest F n b W} {t' : PacketTest F n b W'} (h : HEq t t')
    (ht : MemberReady X t) : MemberReady X t' := by
  subst hW
  cases h
  exact ht

end Hilbert16.RawPackets.FramePathSupply
