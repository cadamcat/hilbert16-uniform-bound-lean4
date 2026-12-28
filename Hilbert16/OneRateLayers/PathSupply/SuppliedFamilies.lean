import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GlobalFreeRuleTransport
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedSupplyFreeRules
/-!
# Supplied free-node families

An ℕ-indexed controlled family of selected chart tests with chart background
evaluations, chart rooms and explicit free-node paths, carrying the uniform data of a
selected history family: readiness of its clock-free thresholds on forward
rays, a threshold whose expressions are clock-free or the anchor clock, common
angular controls, receding working anchors and the rate comparison at the
constant `2`.

Source: `03-separation.tex:78–112,1211–1287,1335–1374`; `04-calculus.tex:34–77`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- A family of selected chart tests with explicit free-node paths, chart rooms
and the uniform data of a selected history family at the rate constant `2`.
Source: 03-separation.tex:78–112,1211–1287,1335–1374; 04-calculus.tex:34–77. -/
def SuppliedFreeFamily (X : ChartDispersal A word array E) {W : PacketRequest m n k b}
    (I : ControlledPacketTests F b W ℕ) (Ev : ∀ q, PacketEvaluation X.core (I.test q)) : Prop :=
  (∀ q, ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos (Ev q)) ∧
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

end Hilbert16.OneRateLayers.PathSupply
