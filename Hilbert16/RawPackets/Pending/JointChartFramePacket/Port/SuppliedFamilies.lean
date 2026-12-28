import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.SuppliedFamilies
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Seeds
/-! # Chart path supply in a chart frame: `SuppliedFamilies`

The declarations of the chart path supply that read a chart dispersal, for a dispersal in a
chart frame (`FrameDispersal`). Source: `02-flags.tex:288–774`; `03-separation.tex:78–112`. -/

noncomputable section

namespace Hilbert16.RawPackets.FramePathSupply
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets
open Hilbert16.RawPackets.FramePathSupply

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- A family of selected chart tests with explicit free-node paths, chart rooms
and the uniform data of a selected history family at the rate constant `2`.
Source: 03-separation.tex:78–112,1211–1287,1335–1374; 04-calculus.tex:34–77. -/
def SuppliedFreeFamily (X : FrameDispersal E) {W : PacketRequest m n k b}
    (I : ControlledPacketTests F b W ℕ) (Ev : ∀ q, PacketEvaluation X.core (I.test q)) : Prop :=
  (∀ q, ChartFrameBackgroundEvaluation E X.regular (Ev q)) ∧
    (∀ q, SuppliedTest E (I.test q) (Ev q).lift) ∧
    (∀ q, FollowsFreeRules (I.test q).path) ∧
    I.UniformClockFreeThresholds ∧
    (∀ e ∈ I.threshold.comparisons,
      e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor) ∧
    Nonempty (UniformFamilyControls I) ∧
    Tendsto (fun q => (I.test q).workingAnchor) atTop atTop ∧
    (∀ q (i : Fin m) (u : ℝ), (I.test q).geometry.commonStart < u →
      (I.test q).path.referenceLog i u ≤ 2 * (I.test q).path.rate i u) ∧
    ∀ q, ChartTestRooms E (I.test q)

end Hilbert16.RawPackets.FramePathSupply
