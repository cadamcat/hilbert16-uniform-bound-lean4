import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
/-! # Chart path supply in a chart frame: `FamilyStarts`

The declarations of the chart path supply that read a chart dispersal, for a dispersal in a
chart frame (`FrameDispersal`). Source: `02-flags.tex:288–774`; `03-separation.tex:78–112`. -/

noncomputable section

namespace Hilbert16.RawPackets.FramePathSupply
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets
open Hilbert16.RawPackets.FramePathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The certificate of the families of selected chart states that the chart path supply produces
and continues: their labels grow at the chart's growth constants, and their members have the
later-order chart controls from common starts.
Source: 03-separation.tex:91–112,1211–1299,1335–1374; 04-calculus.tex:288–304. -/
def SuppliedFreeCertified (X : FrameDispersal E) {V : PacketAvailability X.core X.plan}
    {rateConstant : ℝ} (R : PacketRequest m n k b) (S : SelectedHistoryFamily V rateConstant R) :
    Prop :=
  S.LabelGrowth X.growthBound ∧ ChartFamilyStarts E S.family.test

end Hilbert16.RawPackets.FramePathSupply
