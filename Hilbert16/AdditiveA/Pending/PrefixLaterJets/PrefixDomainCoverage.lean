import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.ExtractCoverage
import Hilbert16.AdditiveA.Pending.PrefixRatioCoverage
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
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
/-! # The test inputs lie in the prefix domains -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The ordinary larger room of the working request of the additive prefix plan lies in the ordinary
ball. -/
private theorem prefixDomainCoverage_ordinary_ball (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R : PacketRequest m n k b) :
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.ordinary.larger ⊆
      Metric.ball (complexify b) (additiveOrdRadius X G) := by
  intro x hx
  exact (fitPlanRoom_inside _ _
    (isOpen_additivePlanRoom hmodel X G word (additiveChartData G) _ _)
    (germ_mem_additivePlanRoom hmodel X G word (additiveChartData G) _ _) hx).2.2

/-- A rate comparison of a chart threshold is one of the comparisons of the family threshold. -/
private theorem prefixDomainCoverage_mem_threshold {O : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b O ι) {H : RateThreshold m}
    (hH : ∀ e ∈ H.comparisons, ChartComparison e) :
    ∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
  intro e he
  rcases hH e he with ⟨u, hu⟩ | ⟨u, v, huv, heq⟩
  · obtain ⟨t, ht, hteq⟩ := T.logarithm_comparisons u
    exact ⟨t, ht, hu.trans hteq.symm⟩
  · obtain ⟨t, ht, hteq⟩ := T.gap_comparisons u v huv
    exact ⟨t, ht, heq.trans hteq.symm⟩

/-- Beyond one threshold of the family, the test inputs of the domain of every band room after the outer
leading node lie in the prefix domain of that band, with ordinary part in the ordinary ball of the prefix rooms.

Proof sketch: as the `j > i` branch of `additivePrefix_coverage` (`Pending/PrefixCoverage.lean:25–130`, the
`hpres`/`hext` step): `hord_ball` and `hord_target` from `fitPlanRoom_inside` and the plan room (as
`extractCoverage_ordinary_ball`, `ExtractCoverage.lean`, and `PrefixCoverage.lean:40–60`), the side-weight clauses
`hw_pres, hw_dep, hw_inner` from `additivePrefixSideWeight_bounds` through `le_max_right`; then at
`M := T.commonBound`, `p := max T.bufferBound T.polylogBound`, `ε := T.geometry_error`:
`additiveGeomPresentation_coverage` (extraction domain), `additivePrefix_ratioMargin_coverage`
(`Pending/PrefixRatioCoverage.lean`) and `prefixExtra_coverage` (`PrefixValues.lean:1653`) fed with it; the
threshold is the concatenation of the three, whose comparisons are `ChartComparison`s, hence in the family
threshold (`T.logarithm_comparisons`, `T.gap_comparisons`, as the private `extractCoverage_chart_mem_threshold`,
`ExtractCoverage.lean`). The family bounds `T.geometry_bound`, `T.buffer_bound`, `T.polylog_bound`,
`T.geometry_error_bound` and `hrooms` supply the test hypotheses. The ordinary ball:
`complexOrdinaryPart_test_input_local` and `hord_ball`.
Source: `04-calculus.tex:90–158`; `06-additive.tex:1209–1300`. -/
theorem additive_band_prefixDomain_coverage (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (sign : Bool) (j : Fin m) (hj : additiveOuterLeadNode hmodel G < j) :
    ∃ H₀ : RateThreshold m, (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i' z, z ∈ ((T.test i').geometry.room sign j).domain → H₀.Ready (T.test i').path z.re →
        (T.test i').input z ∈ additivePrefixDomain hmodel X G sign j.val ∧
        complexOrdinaryPart ((T.test i').input z) ∈
          Metric.ball (complexify b) (additiveOrdRadius X G) := by
  have hwplan : additivePrefixSideWeight hmodel X G word
      (buildInitialPlan_local ((additivePrefixJet hmodel X G word
        (additivePrefixData_mk hmodel X G word)).toCore (additiveMap_nodes_pos hmodel G)) R').working ≤
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight :=
    le_max_right _ _
  obtain ⟨_, hw_pres, _, _, hw_dep, hw_inner⟩ :=
    additivePrefixSideWeight_bounds hmodel X G word _ hwplan
  have hord_ball : ∀ (S : PacketTest F n b (additivePrefixPlan hmodel X G word
        (additivePrefixData_mk hmodel X G word) R').working) (sg : Bool) (jj : Fin m) (z : ℂ),
      z ∈ (S.geometry.room sg jj).domain →
      S.ordinary.value z ∈ Metric.ball (complexify b) (additiveOrdRadius X G) :=
    fun S sg jj z hz =>
      prefixDomainCoverage_ordinary_ball hmodel X G word R' (S.room_ordinary_range hz).2
  have hord_target : ∀ (S : PacketTest F n b (additivePrefixPlan hmodel X G word
        (additivePrefixData_mk hmodel X G word) R').working) (sg : Bool) (jj : Fin m) (z : ℂ),
      z ∈ (S.geometry.room sg jj).domain → S.ordinary.value z ∈ additiveOrdTarget X G := by
    intro S sg jj z hz
    have hb := hord_ball S sg jj z hz
    apply additiveGeomOrdDomain_subset_target X G
    unfold additiveGeomOrdDomain
    rw [Metric.mem_ball] at hb ⊢
    linarith [additiveOrdRadius_pos X G]
  obtain ⟨H_pres, hH_pres, hpres⟩ := additiveGeomPresentation_coverage hmodel X G
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working
    hord_ball hw_pres T.commonBound (max T.bufferBound T.polylogBound) T.geometry_error
  obtain ⟨Hr, hHr, hratio⟩ := additivePrefix_ratioMargin_coverage hmodel X G
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working
    hord_target hw_dep hw_inner T.commonBound (max T.bufferBound T.polylogBound) T.geometry_error
  obtain ⟨H_ext, hH_ext, hext⟩ := prefixExtra_coverage hmodel X G
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working
    hord_target hw_dep hw_inner T.commonBound (max T.bufferBound T.polylogBound) T.geometry_error
    Hr hratio
  let H₀ : RateThreshold m := ⟨H_pres.comparisons ++ H_ext.comparisons ++ Hr.comparisons⟩
  refine ⟨H₀, ?_, ?_⟩
  · intro e he
    simp only [H₀, List.mem_append] at he
    rcases he with (he1 | he2) | he3
    · exact prefixDomainCoverage_mem_threshold T hH_pres e he1
    · exact prefixDomainCoverage_mem_threshold T hH_ext e he2
    · exact prefixDomainCoverage_mem_threshold T hHr e he3
  intro i' z hz hr
  have hr_pres : H_pres.Ready (T.test i').path z.re := fun e he => hr e (by simp [H₀, he])
  have hr_ext : H_ext.Ready (T.test i').path z.re := fun e he => hr e (by simp [H₀, he])
  have hr_rat : Hr.Ready (T.test i').path z.re := fun e he => hr e (by simp [H₀, he])
  have hin : (T.test i').input z ∈ (additiveGeomPresentation hmodel X G).extractDomain j.val :=
    hpres (T.test i').errorFromStart (hrooms i') (T.geometry_bound i')
      ((T.buffer_bound i').trans (le_max_left _ _))
      ((T.polylog_bound i').trans (le_max_right _ _))
      (T.errorFromStart_error_le i') sign j z hz hr_pres
  refine ⟨?_, ?_⟩
  · exact hext (T.test i').errorFromStart (hrooms i') (T.geometry_bound i')
      ((T.buffer_bound i').trans (le_max_left _ _))
      ((T.polylog_bound i').trans (le_max_right _ _))
      (T.errorFromStart_error_le i') sign j z hj hz hin hr_ext hr_rat
  · rw [complexOrdinaryPart_test_input_local]
    exact hord_ball (T.test i') sign j z hz

end Hilbert16.AdditiveA
