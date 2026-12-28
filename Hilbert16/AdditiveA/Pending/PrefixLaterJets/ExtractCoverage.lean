import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.PrefixSupport
/-! # The test inputs lie in the extraction domains -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The ordinary larger room of the working request of the additive prefix plan lies in the ordinary
ball. -/
private theorem extractCoverage_ordinary_ball (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R : PacketRequest m n k b) :
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.ordinary.larger ⊆
      Metric.ball (complexify b) (additiveOrdRadius X G) := by
  intro x hx
  exact (fitPlanRoom_inside _ _
    (isOpen_additivePlanRoom hmodel X G word (additiveChartData G) _ _)
    (germ_mem_additivePlanRoom hmodel X G word (additiveChartData G) _ _) hx).2.2

/-- A rate comparison of a chart threshold is one of the comparisons of the family threshold. -/
private theorem extractCoverage_chart_mem_threshold {O : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b O ι) {H : RateThreshold m}
    (hH : ∀ e ∈ H.comparisons, ChartComparison e) :
    ∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
  intro e he
  rcases hH e he with ⟨u, hu⟩ | ⟨u, v, huv, heq⟩
  · obtain ⟨t, ht, hteq⟩ := T.logarithm_comparisons u
    exact ⟨t, ht, hu.trans hteq.symm⟩
  · obtain ⟨t, ht, hteq⟩ := T.gap_comparisons u v huv
    exact ⟨t, ht, heq.trans hteq.symm⟩

/-- Beyond one threshold of the family, the test inputs of the domain of every band room lie in the
extraction domain of the geometric presentation at that band, with ordinary part in the ordinary
ball of the prefix rooms.

Proof sketch: as the first part of `additivePrefix_coverage` (`Pending/PrefixCoverage.lean:25–80`):
`hord_ball` from `fitPlanRoom_inside` and the plan room (`additivePlanRoom`, third component), the
side-weight clause `hw_pres` from `additivePrefixSideWeight_bounds` (`PrefixValues.lean`) through
`fitPlanRoom_sideWeight` (`le_max_right`), then `additiveGeomPresentation_coverage`
(`PrefixValues.lean:960`) at `M := T.commonBound`, `p := max T.bufferBound T.polylogBound`,
`ε := T.geometry_error` with the family bounds `T.geometry_bound`, `T.buffer_bound`, `T.polylog_bound`,
`T.geometry_error_bound`; its comparisons are `ChartComparison`s, hence lie in the family threshold
(`T.logarithm_comparisons`, `T.gap_comparisons`, as in `ClockMargin.lean`). The ordinary ball:
`complexOrdinaryPart_test_input_local` and `hord_ball`. Source: `07-regular.tex:436–447`;
`04-calculus.tex:90–158`. -/
theorem additive_band_extractDomain_coverage (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (sign : Bool) (j : Fin m) :
    ∃ H₀ : RateThreshold m, (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i' z, z ∈ ((T.test i').geometry.room sign j).domain → H₀.Ready (T.test i').path z.re →
        (T.test i').input z ∈ (additiveGeomPresentation hmodel X G).extractDomain j.val ∧
        complexOrdinaryPart ((T.test i').input z) ∈
          Metric.ball (complexify b) (additiveOrdRadius X G) := by
  have hwplan : additivePrefixSideWeight hmodel X G word
      (buildInitialPlan_local ((additivePrefixJet hmodel X G word
        (additivePrefixData_mk hmodel X G word)).toCore (additiveMap_nodes_pos hmodel G)) R').working ≤
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight :=
    le_max_right _ _
  obtain ⟨_, hw_pres, _, _, _, _⟩ :=
    additivePrefixSideWeight_bounds hmodel X G word _ hwplan
  have hord_ball : ∀ (S : PacketTest F n b (additivePrefixPlan hmodel X G word
        (additivePrefixData_mk hmodel X G word) R').working) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ (S.geometry.room sign j).domain →
      S.ordinary.value z ∈ Metric.ball (complexify b) (additiveOrdRadius X G) :=
    fun S sign j z hz =>
      extractCoverage_ordinary_ball hmodel X G word R' (S.room_ordinary_range hz).2
  obtain ⟨H, hHC, hH⟩ := additiveGeomPresentation_coverage hmodel X G
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working
    hord_ball hw_pres T.commonBound (max T.bufferBound T.polylogBound) T.geometry_error
  refine ⟨H, extractCoverage_chart_mem_threshold T hHC, ?_⟩
  intro i' z hz hr
  refine ⟨?_, ?_⟩
  · exact hH (T.test i').errorFromStart (hrooms i') (T.geometry_bound i')
      ((T.buffer_bound i').trans (le_max_left _ _))
      ((T.polylog_bound i').trans (le_max_right _ _))
      (T.errorFromStart_error_le i') sign j z hz hr
  · rw [complexOrdinaryPart_test_input_local]
    exact hord_ball (T.test i') sign j z hz

end Hilbert16.AdditiveA
