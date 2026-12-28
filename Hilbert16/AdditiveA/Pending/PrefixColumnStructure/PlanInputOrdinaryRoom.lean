import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PlanRoom
/-! # The ordinary inputs of a refined prefix plan -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The working ordinary room of the additive prefix plan lies in the ordinary ball: the
fitted room lies in the planned room, whose last component is the prefix ordinary room. -/
private theorem additivePrefixPlan_larger_subset_ball (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R : PacketRequest m n k b) :
    (additivePrefixPlan hmodel X G word
        (additivePrefixData_mk hmodel X G word) R).working.ordinary.larger ⊆
      Metric.ball (complexify b) (additiveOrdRadius X G) := by
  intro x hx
  exact (fitPlanRoom_inside _ _
    (isOpen_additivePlanRoom hmodel X G word (additiveChartData G) _ _)
    (germ_mem_additivePlanRoom hmodel X G word (additiveChartData G) _ _) hx).2.2

/-- The last clause of `hO` embeds the ordinary larger room of `O` in
the plan's ordinary larger room. Apply `fitPlanRoom_inside` to the
initial plan of `additivePrefixJet`; the last component of its
`additivePlanRoom` membership is the ordinary ball. Finally rewrite
`complexOrdinaryPart_test_input_local` and use `full_ordinary_range`.
Source: `06-additive.tex:1588–1748`; `04-calculus.tex:90–158`. -/
theorem additivePrefix_plan_input_ordinaryBall (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R O : PacketRequest m n k b)
    (hO : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.Refines O)
    (T : PacketTest F n b O) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (T.geometry.room sign j).domain) :
    complexOrdinaryPart (T.input z) ∈ Metric.ball (complexify b) (additiveOrdRadius X G) := by
  rw [complexOrdinaryPart_test_input_local T z]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hlarge, -⟩ := hO
  exact additivePrefixPlan_larger_subset_ball hmodel X G word R
    (hlarge (T.room_ordinary_range hz).2)

end Hilbert16.AdditiveA
