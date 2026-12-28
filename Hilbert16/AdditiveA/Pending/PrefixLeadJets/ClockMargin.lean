import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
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
/-! # The clocks keep a fixed margin in their rooms on the outer leading fringe -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A rate comparison of a coverage threshold is one of the comparisons already listed by the family
threshold. -/
private theorem chartComparison_mem_threshold {O : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b O ι) {H : RateThreshold m}
    (hH : ∀ e ∈ H.comparisons, ChartComparison e) :
    ∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
  intro e he
  rcases hH e he with ⟨u, hu⟩ | ⟨u, v, huv, heq⟩
  · obtain ⟨t, ht, hteq⟩ := T.logarithm_comparisons u
    exact ⟨t, ht, hu.trans hteq.symm⟩
  · obtain ⟨t, ht, hteq⟩ := T.gap_comparisons u v huv
    exact ⟨t, ht, heq.trans hteq.symm⟩

/-- On the fringe of a band room the signed height is at least `good - collar`, which is positive
because the collar is smaller than a quarter of the good contour. So the effective lateral sign
equals the sign of the room. -/
private theorem effectiveLateralSign_of_fringe {sign : Bool} (B : BandRoom sign) {z : ℂ}
    (hz : z ∈ B.fringe) : effectiveLateralSign sign z = sign := by
  have hsmall := B.collar_small z.re hz.1.1
  have hpos : 0 ≤ signedHeight sign z := by
    linarith [hz.2.1, hsmall.1, hsmall.2]
  unfold effectiveLateralSign
  exact ite_eq_left hpos

/-- The ordinary larger room of the working request of the additive prefix plan lies in the ordinary
ball. Local copy of the argument in `additivePrefix_plan_input_ordinaryBall`. -/
private theorem additivePrefixPlan_ordinary_ball_local (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R : PacketRequest m n k b) :
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.ordinary.larger ⊆
      Metric.ball (complexify b) (additiveOrdRadius X G) := by
  intro x hx
  exact (fitPlanRoom_inside _ _
    (isOpen_additivePlanRoom hmodel X G word (additiveChartData G) _ _)
    (germ_mem_additivePlanRoom hmodel X G word (additiveChartData G) _ _) hx).2.2

/-- A uniform margin between inner clock rooms: a closed disc of a fixed radius about any point of
the room with threshold `T` and half angle lies in the room with threshold `threshold` and angle
`angle`. Local copy of `additiveInnerRoom_exists_uniform_closedBall`, with the same proof.
Source: `06-additive.tex:1209–1300,1436–1450`; `07-regular.tex:528–557`. -/
private theorem additiveInnerRoom_exists_uniform_closedBall_local (threshold T angle : ℝ)
    (hT : threshold < T) (hTpos : 0 < T) (hangle : 0 < angle) :
    ∃ η : ℝ, 0 < η ∧ ∀ (sign : Bool) (q : ℂ),
      q ∈ additiveInnerRoom T (angle / 2) sign →
        Metric.closedBall q η ⊆ additiveInnerRoom threshold angle sign := by
  have hden : (0 : ℝ) < 4 * (angle + 1) := by linarith
  have hη1 : (0 : ℝ) < (T - threshold) / 2 := by linarith
  have hη2 : (0 : ℝ) < angle * T / (4 * (angle + 1)) := div_pos (mul_pos hangle hTpos) hden
  obtain ⟨η, hηpos, hηa, hηb⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ (T - threshold) / 2 ∧
      η * (4 * (angle + 1)) ≤ angle * T :=
    ⟨min ((T - threshold) / 2) (angle * T / (4 * (angle + 1))), lt_min hη1 hη2,
      min_le_left _ _, (le_div_iff₀ hden).mp (min_le_right _ _)⟩
  have hB : 0 < angle * T := mul_pos hangle hTpos
  refine ⟨η, hηpos, ?_⟩
  intro sign q hq q' hq'
  simp only [additiveInnerRoom, Set.mem_ofPred_eq] at hq ⊢
  obtain ⟨hx, hang⟩ := hq
  have hd : dist q' q ≤ η := Metric.mem_closedBall.mp hq'
  rw [Complex.dist_eq] at hd
  obtain ⟨hre1, hre2⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans hd)
  obtain ⟨him1, him2⟩ := abs_le.mp ((Complex.abs_im_le_norm _).trans hd)
  simp only [Complex.sub_re, Complex.sub_im] at hre1 hre2 him1 him2
  have hxT : angle * T < angle * q.re := mul_lt_mul_of_pos_left hx hangle
  have hx1 : angle * (-η) ≤ angle * (q'.re - q.re) := mul_le_mul_of_nonneg_left hre1 hangle.le
  have hx2 : angle * (q'.re - q.re) ≤ angle * η := mul_le_mul_of_nonneg_left hre2 hangle.le
  split_ifs at hang ⊢ with hs
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- On the fringe of the outer leading band, beyond one threshold of the family, closed discs of a
fixed radius `η` about the outer clock and (for a primary inner clock) about the inner clock at
the test input lie in the inner room of the charge data, on the lateral side `sign`.

Proof sketch: for the outer clock apply `primary_clock_innerRoom_coverage` (`PrefixValues.lean:1065`)
with `c := (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient`, `l := i`,
`ordFn := chartClock1Ord G`, `K_ord_bd := |clockOrdinaryPart_local (G.clockExpression 1) b| + 1`
(bound on the ordinary room `additiveOrdTarget`, via `additivePrefix_plan_input_ordinaryBall` and
`ball_four_additiveOrdRadius_subset`), threshold `X.threshold + 1`, angle `X.angle / 2`,
`M := T.commonBound`, `p := max T.bufferBound T.polylogBound`, `ε := T.geometry_error`; its side-weight
premise from `additivePrefixSideWeight_bounds` (`PrefixValues.lean:60`, `dominanceSideWeight P1 i`)
through `fitPlanRoom_sideWeight` and `side_weight_guard`; `ChartComparison` comparisons lie in the
family threshold (`T.logarithm_comparisons`, `T.gap_comparisons`). The sum is `chartClock1Val G (input z)`
(`chartClock1Val_eq_sum`, `additiveMap_clockExpression_one`, `complexOrdinaryPart_test_input_local`), and
`effectiveLateralSign sign z = sign` on the fringe (`signedHeight > good − collar > 0`,
`collar_small`). For the primary inner clock the same with `(G.primary r0).coefficient` and its lead
`l > i` (`j := i ≤ l`). Then `additiveInnerRoom_exists_uniform_closedBall`
(`PrefixColumnStructure/InnerRoomMargin.lean`) with `T := X.threshold + 1` gives `η`; take the
minimum of the two radii. Source: `06-additive.tex:129–163,1300–1312`. -/
theorem additive_leadFringe_clockMargin (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (sign : Bool) :
    ∃ (η : ℝ) (H₀ : RateThreshold m), 0 < η ∧
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i' z, z ∈ ((T.test i').geometry.room sign (additiveOuterLeadNode hmodel G)).fringe →
        H₀.Ready (T.test i').path z.re →
        Metric.closedBall (chartClock1Val G ((T.test i').input z)) η ⊆
            additiveInnerRoom X.threshold X.angle sign ∧
          ∀ r0, G.clockExpression 0 = .primary r0 →
            Metric.closedBall (chartClock0Val G ((T.test i').input z)) η ⊆
              additiveInnerRoom X.threshold X.angle sign := by
  classical
  obtain ⟨η, hη, hmargin⟩ := additiveInnerRoom_exists_uniform_closedBall_local X.threshold
    (X.threshold + 1) X.angle (by linarith) (by linarith [X.threshold_large]) X.angle_positive
  let Pinit := buildInitialPlan_local
    ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
      (additiveMap_nodes_pos hmodel G)) R'
  have hwplan : additivePrefixSideWeight hmodel X G word Pinit.working ≤
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight :=
    le_max_right _ _
  have hwbounds := additivePrefixSideWeight_bounds hmodel X G word Pinit.working hwplan
  have hordgeom : ∀ (i' : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((T.test i').geometry.room sign j).domain →
        (T.test i').ordinary.value z ∈ additiveGeomOrdDomain X G := by
    intro i' sign j z hz
    have hball := additivePrefixPlan_ordinary_ball_local hmodel X G word R'
      ((T.test i').room_ordinary_range hz).2
    exact Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hball
  have hbounds : ∀ (i' : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((T.test i').geometry.room sign j).domain →
        ‖chartClock0Ord G ((T.test i').ordinary.value z)‖ <
            |(clockOrdinaryPart_local (G.clockExpression 0)) b| + 1 ∧
          ‖chartClock1Ord G ((T.test i').ordinary.value z)‖ <
            |(clockOrdinaryPart_local (G.clockExpression 1)) b| + 1 := by
    intro i' sign j z hz
    have htarget := additiveGeomOrdDomain_subset_target X G (hordgeom i' sign j z hz)
    exact ⟨htarget.2.2.1, htarget.2.2.2.1⟩
  -- Outer clock: coverage at the outer leading node.
  have hPlead := Classical.choose_spec
    (G.primary (additiveOuterPrimaryIndex hmodel G)).positive_leading
  have hK1 : (0 : ℝ) ≤ |(clockOrdinaryPart_local (G.clockExpression 1)) b| + 1 := by positivity
  obtain ⟨Hout, hHoutC, hcovOut⟩ := primary_clock_innerRoom_coverage (D := D)
    (ordFn := chartClock1Ord G) hPlead.1 hPlead.2 hK1 (half_pos X.angle_positive)
    (threshold := X.threshold + 1) T.commonBound (max T.bufferBound T.polylogBound)
    T.geometry_error
  -- Inner clock: coverage at the lead of the primary inner clock, if it is primary.
  obtain ⟨Hin, hHinKeys, hHin⟩ : ∃ Hin : RateThreshold m,
      (∀ e ∈ Hin.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ r0 : Fin G.primaryCount, G.clockExpression 0 = .primary r0 →
        ∀ (i' : ι) (z : ℂ), z ∈ ((T.test i').geometry.room sign
            (additiveOuterLeadNode hmodel G)).fringe →
          Hin.Ready (T.test i').path z.re →
          Metric.closedBall (chartClock0Val G ((T.test i').input z)) η ⊆
            additiveInnerRoom X.threshold X.angle sign := by
    by_cases hprim : ∃ r0 : Fin G.primaryCount, G.clockExpression 0 = .primary r0
    · obtain ⟨r₀, hc0⟩ := hprim
      have hPlead0 := Classical.choose_spec (G.primary r₀).positive_leading
      have hK0 : (0 : ℝ) ≤ |(clockOrdinaryPart_local (G.clockExpression 0)) b| + 1 := by
        positivity
      obtain ⟨Hin, hHinC, hcovIn⟩ := primary_clock_innerRoom_coverage (D := D)
        (ordFn := chartClock0Ord G) hPlead0.1 hPlead0.2 hK0 (half_pos X.angle_positive)
        (threshold := X.threshold + 1) T.commonBound (max T.bufferBound T.polylogBound)
        T.geometry_error
      refine ⟨Hin, chartComparison_mem_threshold T hHinC, ?_⟩
      intro _r0' _hc0' i' z hz hr
      have hjl0 : additiveOuterLeadNode hmodel G ≤ primaryLead (G.primary r₀) :=
        (inner_retirement_order_local hmodel G hc0).1.le
      have hqeqIn : chartClock0Val G ((T.test i').input z) =
          (∑ u : Fin m, ((G.primary r₀).coefficient u : ℂ) *
            flagScales (additiveChartExtension G) ((T.test i').input z) u) +
          chartClock0Ord G ((T.test i').ordinary.value z) := by
        rw [chartClock0Val_eq_sum, hc0, complexOrdinaryPart_test_input_local]
        rfl
      have hmemIn := (hcovIn (additiveChartExtension G) (T.test i').errorFromStart (hrooms i')
        ((hwbounds.2.2.2.2.2 r₀ hc0).1.trans (T.test i').side_weight_guard)
        (T.geometry_bound i') ((T.buffer_bound i').trans (le_max_left _ _))
        ((T.polylog_bound i').trans (le_max_right _ _)) (T.errorFromStart_error_le i')
        sign (additiveOuterLeadNode hmodel G) z hjl0 hz.1
        (hbounds i' sign (additiveOuterLeadNode hmodel G) z hz.1).1.le hr).2
      try simp only [PacketTest.errorFromStart_input, PacketTest.errorFromStart_ordinary] at hmemIn
      rw [effectiveLateralSign_of_fringe _ hz, ← hqeqIn] at hmemIn
      exact hmargin sign _ hmemIn
    · refine ⟨⟨[]⟩, fun e he => by simp at he, fun r0 hc0 => absurd ⟨r0, hc0⟩ hprim⟩
  refine ⟨η, ⟨Hout.comparisons ++ Hin.comparisons⟩, hη, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact chartComparison_mem_threshold T hHoutC e h
    · exact hHinKeys e h
  · intro i' z hz hr
    have hrOut : Hout.Ready (T.test i').path z.re :=
      fun e he => hr e (List.mem_append_left _ he)
    have hrIn : Hin.Ready (T.test i').path z.re :=
      fun e he => hr e (List.mem_append_right _ he)
    refine ⟨?_, fun r0 hc0 => hHin r0 hc0 i' z hz hrIn⟩
    have hqeqOut : chartClock1Val G ((T.test i').input z) =
        (∑ u : Fin m, ((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u : ℂ) *
          flagScales (additiveChartExtension G) ((T.test i').input z) u) +
        chartClock1Ord G ((T.test i').ordinary.value z) := by
      rw [chartClock1Val_eq_sum, additiveMap_clockExpression_one hmodel G,
        complexOrdinaryPart_test_input_local]
      rfl
    have hmemOut := (hcovOut (additiveChartExtension G) (T.test i').errorFromStart (hrooms i')
      (hwbounds.2.2.1.trans (T.test i').side_weight_guard)
      (T.geometry_bound i') ((T.buffer_bound i').trans (le_max_left _ _))
      ((T.polylog_bound i').trans (le_max_right _ _)) (T.errorFromStart_error_le i')
      sign (additiveOuterLeadNode hmodel G) z le_rfl hz.1
      (hbounds i' sign (additiveOuterLeadNode hmodel G) z hz.1).2.le hrOut).2
    try simp only [PacketTest.errorFromStart_input, PacketTest.errorFromStart_ordinary] at hmemOut
    rw [effectiveLateralSign_of_fringe _ hz, ← hqeqOut] at hmemOut
    exact hmargin sign _ hmemOut

end Hilbert16.AdditiveA
