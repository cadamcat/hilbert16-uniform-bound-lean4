import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.PathStart
/-! # Selected chart states with explicit free-node provenance -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- A selected chart state together with the explicit free-node formulas of
its actual path. The same anchor data and tunings serve every free node.
Source: 02-flags.tex:288–336,338–364,389–392; 03-separation.tex:106–112. -/
def SuppliedFreeState (X : ChartDispersal A word array E)
    (s : PacketPathState X.core) : Prop :=
  SuppliedState X s ∧ FollowsFreeRules (s.family.test ()).path

/-- A selected chart state with explicit free-node provenance at a planned request. Successor
families keep the ordinary rooms of planned requests (`ChartDispersal.plan_keeps`).
Source: 03-separation.tex:91–112,1146–1162. -/
def PlannedFreeState (X : ChartDispersal A word array E)
    (s : PacketPathState X.core) : Prop :=
  SuppliedFreeState X s ∧ ∃ R₀, s.request = (X.plan R₀).working

/-- A planned selected chart state whose test carries the chart rooms of `E` (`ChartTestRooms`):
the states of the chart path supply, on whose tests the chart estimates start.
Source: 03-separation.tex:91–112,1146–1162; 04-calculus.tex:141–158. -/
def PlannedFreeStateWithRooms (X : ChartDispersal A word array E)
    (s : PacketPathState X.core) : Prop :=
  PlannedFreeState X s ∧ ChartTestRooms E (s.family.test ())

/-- Raising the start copies every function and anchor datum read by the
global free-node formulas.
Source: 03-separation.tex:106–112; 02-flags.tex:288–336. -/
theorem followsFreeRules_withStart (P : FreePath F) (s : ℝ)
    (hs : P.start ≤ s) (hsa : s < P.anchor) :
    FollowsFreeRules (FreePath.withStart P s hs hsa) = FollowsFreeRules P := rfl

end Hilbert16.OneRateLayers.PathSupply
