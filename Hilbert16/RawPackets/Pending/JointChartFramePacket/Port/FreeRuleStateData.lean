import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
/-! # Chart path supply in a chart frame: `FreeRuleStateData`

The declarations of the chart path supply that read a chart dispersal, for a dispersal in a
chart frame (`FrameDispersal`). Source: `02-flags.tex:288–774`; `03-separation.tex:78–112`. -/

noncomputable section

namespace Hilbert16.RawPackets.FramePathSupply
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets
open Hilbert16.RawPackets.FramePathSupply

open Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- A selected chart state together with the explicit free-node formulas of
its actual path. The same anchor data and tunings serve every free node.
Source: 02-flags.tex:288–336,338–364,389–392; 03-separation.tex:106–112. -/
def SuppliedFreeState (X : FrameDispersal E)
    (s : PacketPathState X.core) : Prop :=
  SuppliedState X s ∧ FollowsFreeRules (s.family.test ()).path

/-- A selected chart state with explicit free-node provenance at a planned request. Successor
families keep the ordinary rooms of planned requests (`ChartDispersal.plan_keeps`).
Source: 03-separation.tex:91–112,1146–1162. -/
def PlannedFreeState (X : FrameDispersal E)
    (s : PacketPathState X.core) : Prop :=
  SuppliedFreeState X s ∧ ∃ R₀, s.request = (X.plan R₀).working

/-- A planned selected chart state whose test carries the chart rooms of `E` (`ChartTestRooms`):
the states of the chart path supply, on whose tests the chart estimates start.
Source: 03-separation.tex:91–112,1146–1162; 04-calculus.tex:141–158. -/
def PlannedFreeStateWithRooms (X : FrameDispersal E)
    (s : PacketPathState X.core) : Prop :=
  PlannedFreeState X s ∧ ChartTestRooms E (s.family.test ())

end Hilbert16.RawPackets.FramePathSupply
