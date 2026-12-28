import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Members
/-! # Selected states of a frame dispersal with its members

The selected states of the chart path supply of a frame dispersal whose tests are also ready for
every member: their rooms lie in the chart log regions, and every member covers them beyond a
threshold ready on them. Such a state has member evaluations with its own lifts.
Source: `03-separation.tex:91–112`; `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/

noncomputable section

namespace Hilbert16.RawPackets.FramePathSupply

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.RawPackets

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/-- A planned selected chart state with the chart rooms whose test is ready for every member. -/
def JointGood (X : FrameDispersal E) (s : PacketPathState X.core) : Prop :=
  PlannedFreeStateWithRooms X s ∧ MemberReady X (s.family.test ())

/-- A selected state ready for the members has member evaluations with its lifts. -/
theorem JointGood.memberEvaluation (X : FrameDispersal E) {s : PacketPathState X.core}
    (hs : JointGood X s) (c : X.Member) :
    ∃ Ev : PacketEvaluation (X.member c) (s.family.test ()),
      Ev.lift = (s.evaluation ()).lift ∧ ChartFrameBackgroundEvaluation E X.regular Ev := by
  obtain ⟨⟨⟨⟨⟨hbg, hlift, -, Cx, hdet⟩, -⟩, -⟩, -⟩, hlog, hcov⟩ := hs
  obtain ⟨H, hH, hready⟩ := hcov c
  obtain ⟨Ev, hEv, hEvbg⟩ := X.member_evaluation c (s.family.test ()) hbg.1 Cx.region_open
    Cx.analytic Cx.smallest_free hdet hlog H hH hready
  exact ⟨Ev, hEv.trans hlift.symm, hEvbg⟩

end Hilbert16.RawPackets.FramePathSupply
