import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberBoundedSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberLargeSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalRatiosClock
import Hilbert16.CleanRoom.Calculus.TerminalWeightedAuxClock
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.HeightOptimization
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SlopeWeights
/-! # Suppression at bounded and large slopes

Source: `03-separation.tex:799–958,1380–1407`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

private theorem growth_le_weight_quarter' {D s C H x : ℝ}
    (hD : 0 ≤ D) (hx : 0 ≤ x) (hs : s ≤ C * x) (hH : 4 * D * C ≤ H) :
    D * s ≤ H * x / 4 := by
  have hfirst := mul_le_mul_of_nonneg_left hs hD
  have hsecond := mul_le_mul_of_nonneg_right hH hx
  nlinarith only [hfirst, hsecond]

private theorem exp_weighted_quarter_le' {A G H x d J : ℝ}
    (hgrowth : G ≤ H * x / 4) (hcost : d * J ≤ H * x) :
    Real.exp (A + G - (1 - (1 / 4 : ℝ)) * H * x) ≤
      Real.exp A * Real.exp (-(d / 2) * J) := by
  calc
    _ ≤ Real.exp (A - (d / 2) * J) := Real.exp_le_exp.mpr (by nlinarith only [hgrowth, hcost])
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add, neg_mul]

/-- The bounded-slope estimates and the clock on their readiness. -/
structure ClockedBoundedSuppression (G : CoupledFamily A E p ell) (B : CoupledProxyFamily G) (v : ℝ) where
  fringeRate : ℝ → ℝ
  fringeRate_positive : ∀ M : ℝ, 0 < M → 0 < fringeRate M
  fringe : ∀ M : ℝ, 0 < M → ∃ K : ℝ, 0 < K ∧ ∃ H : CoupledFarThreshold G, ClockValuesAtMost H.threshold v ∧
    ∀ i sign (hp : 0 < p.val) z, z ∈ precedingFringeTargets B i sign hp →
      (A.test i).workingAnchor ≤ z.re → H.threshold.Ready (A.test i).path z.re →
      precedingSlope (A.test i).path p hp z.re ≤ M →
      ‖B.value i z‖ ≤ K * Real.exp (-fringeRate M * (A.test i).path.joinCost (previousLevel p hp) z.re)
  centralRate : ℝ → ℝ → ℝ
  centralRate_positive : ∀ low high : ℝ, 0 < low → low ≤ high → 0 < centralRate low high
  central : ∀ low high : ℝ, 0 < low → low ≤ high → ∃ K : ℝ, 0 < K ∧ ∃ H : CoupledFarThreshold G, ClockValuesAtMost H.threshold v ∧
    ∀ i (hp : 0 < p.val) z, z ∈ centralCoupledTargets B i →
      (A.test i).workingAnchor ≤ z.re → H.threshold.Ready (A.test i).path z.re →
      low ≤ precedingSlope (A.test i).path p hp z.re →
      precedingSlope (A.test i).path p hp z.re ≤ high →
      ‖B.value i z‖ ≤ K * Real.exp (-centralRate low high * (A.test i).path.joinCost (previousLevel p hp) z.re)

/-- The weighted estimate can use the clock bound of the chosen source ratio. -/
theorem exists_bounded_fringe_weighted_bound_of_ratio_clockWithin {G : CoupledFamily A E p ell} (B : CoupledProxyFamily G)
    {growth : CoupledProxyGrowth G B} {L : CoupledLeftColumns G B growth}
    (weighted : WeightedCoupledEstimate G B L) {v : ℝ} {ρ M : ℝ} (hρ : 0 < ρ) (far₀ : CoupledFarThreshold G)
    (c : ℝ) (hc : 0 < c)
    (hbounded : ∃ H : CoupledFarThreshold G, ClockValuesAtMost H.threshold v ∧
      (∀ i u, H.threshold.Ready (A.test i).path u → far₀.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (hp : 0 < p.val) a,
        a ∈ precedingFringeTargets B i sign hp → H.threshold.Ready (A.test i).path a.re →
        precedingSlope (A.test i).path p hp a.re ≤ M →
        ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
          (A.test i).geometry.commonStart + 1 ≤ z.re →
          ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
          c * Real.exp (precedingGap (A.test i).path p hp a.re) /
            precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
              ((G.packet i sourceSign).source q).cost z) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u →
        far₀.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (hp : 0 < p.val) a, a ∈ precedingFringeTargets B i sign hp →
        far.threshold.Ready (A.test i).path a.re →
        precedingSlope (A.test i).path p hp a.re ≤ M → L.column i < a.re →
        sSup (leftProxyHeights B i (L.column i)) ≤ ρ * B.x i a →
        let H := weighted.precision / 2 *
          (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
            precedingGapSpeed (A.test i).path p hp a.re)
        0 < H ∧ ‖B.value i a‖ ≤ Real.exp (weighted.additiveConstant +
          weighted.growthCoefficient * (B.scale i p a).re - (1 - ρ) * H * B.x i a) := by
  obtain ⟨far, farClock, hfar, hcost⟩ := hbounded
  refine ⟨far, farClock, hfar, ?_⟩
  intro i sign hp a ha hready hslope hleft hleftheight
  have hdom : a ∈ B.domain i := ⟨sign, ha.1⟩
  let H := weighted.precision / 2 *
    (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
      precedingGapSpeed (A.test i).path p hp a.re)
  have hH : 0 < H := mul_pos (div_pos weighted.precision_positive zero_lt_two)
    (div_pos (mul_pos hc (Real.exp_pos _)) (precedingGapSpeed_pos_of_proxy_mem B hp hdom))
  refine ⟨hH, ?_⟩
  exact norm_value_le_of_source_ratio B weighted hH hρ.le hdom hleft hleftheight
    le_rfl fun sourceSign q z hz hleft_z =>
      hcost i sign hp a ha hready hslope sourceSign q z hz
        (by linarith [L.commonStart_backstep i, growth.backstep_pos hp, (A.test i).geometry_backstep])

/-- The weighted estimate can use the clock bound of the chosen source ratio. -/
theorem exists_bounded_central_weighted_bound_of_ratio_clockWithin {G : CoupledFamily A E p ell} (B : CoupledProxyFamily G)
    {growth : CoupledProxyGrowth G B} {L : CoupledLeftColumns G B growth}
    (weighted : WeightedCoupledEstimate G B L) {v : ℝ} {ρ low high : ℝ}
    (hρ : 0 < ρ) (far₀ : CoupledFarThreshold G) (c : ℝ) (hc : 0 < c)
    (hbounded : ∃ H : CoupledFarThreshold G, ClockValuesAtMost H.threshold v ∧
      (∀ i u, H.threshold.Ready (A.test i).path u → far₀.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        H.threshold.Ready (A.test i).path a.re →
        low ≤ precedingSlope (A.test i).path p hp a.re →
        precedingSlope (A.test i).path p hp a.re ≤ high →
        ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
          (A.test i).geometry.commonStart + 1 ≤ z.re →
          ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
          c * Real.exp (precedingGap (A.test i).path p hp a.re) /
            precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
              ((G.packet i sourceSign).source q).cost z) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u →
        far₀.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        far.threshold.Ready (A.test i).path a.re →
        low ≤ precedingSlope (A.test i).path p hp a.re →
        precedingSlope (A.test i).path p hp a.re ≤ high → L.column i < a.re →
        sSup (leftProxyHeights B i (L.column i)) ≤ ρ * B.x i a →
        let H := weighted.precision / 2 *
          (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
            precedingGapSpeed (A.test i).path p hp a.re)
        0 < H ∧ ‖B.value i a‖ ≤ Real.exp (weighted.additiveConstant +
          weighted.growthCoefficient * (B.scale i p a).re - (1 - ρ) * H * B.x i a) := by
  obtain ⟨far, farClock, hfar, hcost⟩ := hbounded
  refine ⟨far, farClock, hfar, ?_⟩
  intro i hp a ha hready hslopeLow hslopeHigh hleft hleftheight
  let H := weighted.precision / 2 *
    (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
      precedingGapSpeed (A.test i).path p hp a.re)
  have hH : 0 < H := mul_pos (div_pos weighted.precision_positive zero_lt_two)
    (div_pos (mul_pos hc (Real.exp_pos _)) (precedingGapSpeed_pos_of_proxy_mem B hp ha.1))
  refine ⟨hH, ?_⟩
  exact norm_value_le_of_source_ratio B weighted hH hρ.le ha.1 hleft hleftheight
    le_rfl fun sourceSign q z hz hleft_z =>
      hcost i hp a ha hready hslopeLow hslopeHigh sourceSign q z hz
        (by linarith [L.commonStart_backstep i, growth.backstep_pos hp, (A.test i).geometry_backstep])

/-- The weighted estimate can use the clock bound of the chosen source ratio. -/
theorem exists_large_central_weighted_bound_of_ratio_clockWithin {G : CoupledFamily A E p ell} (B : CoupledProxyFamily G)
    {growth : CoupledProxyGrowth G B} {L : CoupledLeftColumns G B growth}
    (weighted : WeightedCoupledEstimate G B L) {v : ℝ} {ρ : ℝ} (hρ : 0 < ρ) (far₀ : CoupledFarThreshold G)
    (c : ℝ) (hc : 0 < c)
    (hlarge : ∃ M : ℝ, M = 1 ∧ 0 < M ∧ ∃ H : CoupledFarThreshold G, ClockValuesAtMost H.threshold v ∧
      (∀ i u, H.threshold.Ready (A.test i).path u → far₀.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        H.threshold.Ready (A.test i).path a.re →
        M ≤ precedingSlope (A.test i).path p hp a.re →
        ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
          (A.test i).geometry.commonStart + 1 ≤ z.re →
          ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
          Real.exp (c * precedingGap (A.test i).path p hp a.re) * B.x i z ≤
            ((G.packet i sourceSign).source q).cost z) :
    ∃ M : ℝ, M = 1 ∧ 0 < M ∧ ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u →
        far₀.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        far.threshold.Ready (A.test i).path a.re →
        M ≤ precedingSlope (A.test i).path p hp a.re → L.column i < a.re →
        sSup (leftProxyHeights B i (L.column i)) ≤ ρ * B.x i a →
        let H := weighted.precision / 2 *
          Real.exp (c * precedingGap (A.test i).path p hp a.re)
        0 < H ∧ ‖B.value i a‖ ≤ Real.exp (weighted.additiveConstant +
          weighted.growthCoefficient * (B.scale i p a).re - (1 - ρ) * H * B.x i a) := by
  obtain ⟨M, hMEq, hM, far, farClock, hfar, hcost⟩ := hlarge
  refine ⟨M, hMEq, hM, far, farClock, hfar, ?_⟩
  intro i hp a ha hready hslope hleft hleftheight
  let H := weighted.precision / 2 * Real.exp (c * precedingGap (A.test i).path p hp a.re)
  have hH : 0 < H := mul_pos (div_pos weighted.precision_positive zero_lt_two) (Real.exp_pos _)
  refine ⟨hH, ?_⟩
  exact norm_value_le_of_source_ratio B weighted hH hρ.le ha.1 hleft hleftheight
    le_rfl fun sourceSign q z hz hleft_z =>
      hcost i hp a ha hready hslope sourceSign q z hz
        (by linarith [L.commonStart_backstep i, growth.backstep_pos hp, (A.test i).geometry_backstep])

/-- The bounded-slope suppression keeps the chosen source and column clocks. -/
theorem separation_bounded_slope_suppression_explicit_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (L : CoupledLeftColumns G B growth)
    (weighted : WeightedCoupledEstimate G B L) {v : ℝ}
    (ratiosClock : ClockValuesAtMost ratios.far.threshold v) (proxyClock : ClockValuesAtMost B.far.threshold v)
    (controlClock : ClockValuesAtMost Q.far.threshold v)
    (e : ℝ) (he : 0 < e) (heps : ∀ i j, j < p → e ≤ (A.test i).geometry.epsilon j) :
    ∃ X : ClockedBoundedSuppression G B v,
      (∀ M, X.fringeRate M = weighted.precision / 2 *
        boundedSlopeFactor G.sourcePrecision B.comparison (1 / 4) M (∑ j, Q.epsilon j) e / ratios.comparison / 2) ∧
      ∀ low high, X.centralRate low high = weighted.precision / 2 *
        boundedCentralSlopeFactor G.sourcePrecision B.comparison (1 / 4) high (∑ j, Q.epsilon j) e /
          ratios.comparison / 2 := by
  have hεs : 0 ≤ ∑ j, Q.epsilon j := Finset.sum_nonneg fun j _ => (Q.epsilon_positive j).le
  have hw : 0 < weighted.precision / 2 := half_pos weighted.precision_positive
  refine ⟨{
    fringeRate := fun M => weighted.precision / 2 *
      boundedSlopeFactor G.sourcePrecision B.comparison (1 / 4) M (∑ j, Q.epsilon j) e / ratios.comparison / 2
    fringeRate_positive := fun M _ => div_pos (div_pos (mul_pos hw
      (boundedSlopeFactor_pos G.sourcePrecision_positive hεs he)) ratios.comparison_positive) two_pos
    fringe := ?_
    centralRate := fun _ high => weighted.precision / 2 *
      boundedCentralSlopeFactor G.sourcePrecision B.comparison (1 / 4) high (∑ j, Q.epsilon j) e /
        ratios.comparison / 2
    centralRate_positive := fun _ _ _ _ => div_pos (div_pos (mul_pos hw
      (boundedCentralSlopeFactor_pos G.sourcePrecision_positive hεs he)) ratios.comparison_positive) two_pos
    central := ?_ }, fun _ => rfl, fun _ _ => rfl⟩
  · intro M hM
    set c := boundedSlopeFactor G.sourcePrecision B.comparison (1 / 4) M (∑ j, Q.epsilon j) e with hcdef
    have hc : 0 < c := boundedSlopeFactor_pos G.sourcePrecision_positive hεs he
    obtain ⟨ratioFar, ratioClock, hratioReady, hratio⟩ :=
      exists_bounded_fringe_weighted_bound_of_ratio_clockWithin B weighted (ρ := 1 / 4) (M := M) (by norm_num) ratios.far c hc
        (exists_bounded_slope_source_ratio_explicit_clockWithin G Q B ratios.far ratiosClock proxyClock controlClock e he heps (1 / 4) M (by norm_num) hM)
    obtain ⟨leftFar, leftClock, _, hleft⟩ :=
      exists_bounded_fringe_left_height_fraction_clockWithin Q B ratios ratiosClock L (ρ := 1 / 4) (by norm_num) hM
    let cWeight := weighted.precision / 2 * c
    have hcWeight : 0 < cWeight := mul_pos (div_pos weighted.precision_positive zero_lt_two) hc
    let base := combineCoupledFarThreshold ratioFar leftFar
    obtain ⟨far, farClock, hbase, hfloor⟩ := exists_bounded_weight_floor_clockWithin Q B base
      (clockValuesAtMost_combine ratioClock leftClock)
      (D := 4 * weighted.growthCoefficient * ratios.comparison) hcWeight
      (mul_pos (mul_pos (by norm_num) weighted.growthCoefficient_positive) ratios.comparison_positive)
    refine ⟨Real.exp weighted.additiveConstant, Real.exp_pos _, far, farClock, ?_⟩
    intro i sign hp z hz hanchor hready hslope
    have hboth := combineCoupledFarThreshold_ready (hbase i z.re hready)
    obtain ⟨hcolumn, hheight⟩ := hleft i sign hp z hz hanchor hboth.2 hslope
    obtain ⟨_, hbound⟩ := hratio i sign hp z hz hboth.1 hslope hcolumn hheight
    have hdom : z ∈ B.domain i := ⟨sign, hz.1⟩
    let H := weighted.precision / 2 *
      (c * Real.exp (precedingGap (A.test i).path p hp z.re) /
        precedingGapSpeed (A.test i).path p hp z.re)
    have hweight : cWeight * Real.exp (precedingGap (A.test i).path p hp z.re) /
        precedingGapSpeed (A.test i).path p hp z.re = H := by dsimp only [H, cWeight]; ring
    have hfloorValue := hfloor i hp z hdom hready
    rw [hweight] at hfloorValue
    have hratioPoint := hratioReady i z.re hboth.1
    have hscale : (B.scale i p z).re ≤ ratios.comparison * B.x i z := by
      simpa only [mul_comm] using (div_le_iff₀ ratios.comparison_positive).mp
        (ratios.fringe_comparison i sign hp z hz hratioPoint).2.2.1
    have hgrowth : weighted.growthCoefficient * (B.scale i p z).re ≤ H * B.x i z / 4 :=
      growth_le_weight_quarter' weighted.growthCoefficient_positive.le (B.positive i z hdom).le
        hscale hfloorValue
    have hcost := bounded_fringe_weight_mul_barrier_ge_joinCost B ratios hp hcWeight hz hratioPoint
    rw [hweight] at hcost
    exact hbound.trans (exp_weighted_quarter_le' hgrowth hcost)
  · intro low high hlow hinterval
    set c := boundedCentralSlopeFactor G.sourcePrecision B.comparison (1 / 4) high (∑ j, Q.epsilon j) e with hcdef
    have hc : 0 < c := boundedCentralSlopeFactor_pos G.sourcePrecision_positive hεs he
    obtain ⟨ratioFar, ratioClock, hratioReady, hratio⟩ :=
      exists_bounded_central_weighted_bound_of_ratio_clockWithin B weighted (ρ := 1 / 4) (low := low) (high := high)
        (by norm_num) ratios.far c hc
        (exists_bounded_central_slope_source_ratio_explicit_clockWithin G Q B ratios.far ratiosClock proxyClock e he heps (1 / 4) low high
          (by norm_num) hlow hinterval)
    obtain ⟨leftFar, leftClock, _, hleft⟩ := exists_central_left_height_fraction_clockWithin B ratios ratiosClock L
      (ρ := 1 / 4) (by norm_num)
    let cWeight := weighted.precision / 2 * c
    have hcWeight : 0 < cWeight := mul_pos (div_pos weighted.precision_positive zero_lt_two) hc
    let base := combineCoupledFarThreshold ratioFar leftFar
    obtain ⟨far, farClock, hbase, hfloor⟩ := exists_bounded_weight_floor_clockWithin Q B base
      (clockValuesAtMost_combine ratioClock leftClock)
      (D := 4 * weighted.growthCoefficient * (B.comparison * ratios.comparison)) hcWeight
      (mul_pos (mul_pos (by norm_num) weighted.growthCoefficient_positive)
        (mul_pos B.comparison_positive ratios.comparison_positive))
    refine ⟨Real.exp weighted.additiveConstant, Real.exp_pos _, far, farClock, ?_⟩
    intro i hp z hz hanchor hready hslopeLow hslopeHigh
    have hboth := combineCoupledFarThreshold_ready (hbase i z.re hready)
    obtain ⟨hcolumn, hheight⟩ := hleft i z hz hanchor hboth.2
    obtain ⟨_, hbound⟩ := hratio i hp z hz hboth.1 hslopeLow hslopeHigh hcolumn hheight
    let H := weighted.precision / 2 *
      (c * Real.exp (precedingGap (A.test i).path p hp z.re) /
        precedingGapSpeed (A.test i).path p hp z.re)
    have hweight : cWeight * Real.exp (precedingGap (A.test i).path p hp z.re) /
        precedingGapSpeed (A.test i).path p hp z.re = H := by dsimp only [H, cWeight]; ring
    have hfloorValue := hfloor i hp z hz.1 hready
    rw [hweight] at hfloorValue
    have hratioPoint := hratioReady i z.re hboth.1
    have hreference : (A.test i).path.scale p z.re ≤ ratios.comparison * B.x i z := by
      simpa only [mul_comm] using (div_le_iff₀ ratios.comparison_positive).mp
        (ratios.central_comparison i z hz hratioPoint).1
    have hscale : (B.scale i p z).re ≤ (B.comparison * ratios.comparison) * B.x i z := by
      calc
        _ ≤ B.comparison * (A.test i).path.scale p z.re := B.scale_real_bound i z (subset_closure hz.1)
        _ ≤ B.comparison * (ratios.comparison * B.x i z) :=
          mul_le_mul_of_nonneg_left hreference B.comparison_positive.le
        _ = _ := by ring
    have hgrowth : weighted.growthCoefficient * (B.scale i p z).re ≤ H * B.x i z / 4 :=
      growth_le_weight_quarter' weighted.growthCoefficient_positive.le (B.positive i z hz.1).le
        hscale hfloorValue
    have hcost := bounded_central_weight_mul_barrier_ge_joinCost B ratios hp hcWeight hz hratioPoint
    rw [hweight] at hcost
    exact hbound.trans (exp_weighted_quarter_le' hgrowth hcost)

/-- The central large-slope estimate uses the same clock allowance. -/
theorem separation_large_slope_central_explicit_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (L : CoupledLeftColumns G B growth)
    (weighted : WeightedCoupledEstimate G B L) {v : ℝ}
    (ratiosClock : ClockValuesAtMost ratios.far.threshold v) (proxyClock : ClockValuesAtMost B.far.threshold v) (N L₀ : ℝ) (hN : 0 ≤ N)
    (hspeed : ∀ i (j : Fin m) (hj : j.val + 1 < m) u, (A.test i).geometry.commonStart < u →
      L₀ ≤ (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      L₀ ≤ (A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      ((A.test i).path.rate j u - (A.test i).path.rate ⟨j.val + 1, hj⟩ u) /
          ((A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u) ≤
        N * (A.test i).path.rate ⟨j.val + 1, hj⟩ u)
    (acoef : ℝ) (hacoefpos : 0 < acoef)
    (hacoeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child) :
    ∃ central : LargeSlopeCentralSuppression G B, ClockValuesAtMost central.far.threshold v ∧ central.precision =
      min (largeSlopeSourceFactor N B.comparison (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2 ∧
      central.slopeThreshold = 1 := by
  set c := largeSlopeSourceFactor N B.comparison (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|) with hcdef
  have hc : 0 < c := largeSlopeSourceFactor_pos B.comparison_positive (by norm_num) hacoefpos
    (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _)
  obtain ⟨M, hMEq, hM, ratioFar, ratioClock, hratioReady, hratio⟩ :=
    exists_large_central_weighted_bound_of_ratio_clockWithin B weighted (ρ := 1 / 4) (by norm_num) ratios.far c hc
      (exists_large_slope_source_ratio_explicit_clockWithin G Q B ratios.far ratiosClock proxyClock N L₀ hN hspeed acoef hacoefpos hacoeff
        (1 / 4) (by norm_num))
  obtain ⟨leftFar, leftClock, _, hleft⟩ := exists_central_left_height_fraction_clockWithin B ratios ratiosClock L
    (ρ := 1 / 4) (by norm_num)
  let d := weighted.precision / 2
  have hd : 0 < d := div_pos weighted.precision_positive zero_lt_two
  obtain ⟨T, _, hnumeric⟩ := exists_exponential_gap_gain_explicit
    weighted.additiveConstant_nonnegative
    (b := weighted.growthCoefficient * B.comparison)
    hc hd ratios.comparison_positive
  let base := combineCoupledFarThreshold ratioFar leftFar
  let far := enlargeCoupledFarThresholdClockFree base T
  set δ : ℝ := min c 1 / 2 with hδdef
  have hδ : 0 < δ := div_pos (lt_min hc one_pos) two_pos
  refine ⟨{
    slopeThreshold := M
    slopeThreshold_positive := hM
    precision := δ
    precision_positive := hδ
    far := far
    bound := ?_
  }, (clockValuesAtMost_combine ratioClock leftClock).enlargeClockFree _, rfl, hMEq⟩
  intro i hp z hz hanchor hready hslope
  have hboth := combineCoupledFarThreshold_ready (raiseComparisonThreshold_ready_base hready)
  obtain ⟨hcolumn, hheight⟩ := hleft i z hz hanchor hboth.2
  obtain ⟨_, hbound⟩ := hratio i hp z hz hboth.1 hslope hcolumn hheight
  have hratioPoint := hratioReady i z.re hboth.1
  let f := (A.test i).path.referenceLog p z.re
  let g := precedingGap (A.test i).path p hp z.re
  obtain ⟨ef, hef, hexprf⟩ := A.logarithm_comparisons p
  have hf := enlargeClockFree_level hready hef (by rw [hexprf]; trivial)
  rw [hexprf] at hf
  change T ≤ f at hf
  have hlevels : previousLevel p hp < p := by change p.val - 1 < p.val; omega
  obtain ⟨eg, heg, hexprg⟩ := A.gap_comparisons (previousLevel p hp) p hlevels
  have hg := enlargeClockFree_level hready heg (by rw [hexprg]; trivial)
  rw [hexprg] at hg
  dsimp only [RateExpression.eval] at hg
  have hgT : T ≤ g := by dsimp only [g, precedingGap]; linarith
  have hscale : weighted.growthCoefficient * (B.scale i p z).re ≤
      (weighted.growthCoefficient * B.comparison) * Real.exp f := by
    calc
      _ ≤ weighted.growthCoefficient * (B.comparison * (A.test i).path.scale p z.re) :=
        mul_le_mul_of_nonneg_left (B.scale_real_bound i z (subset_closure hz.1))
          weighted.growthCoefficient_positive.le
      _ = _ := by dsimp only [f, FreePath.scale]; ring
  have hnum := hnumeric f g (B.x i z) (weighted.growthCoefficient * (B.scale i p z).re)
    hf hgT (ratios.central_comparison i z hz hratioPoint).1 hscale
  have hreference : g + f = (A.test i).path.referenceLog (previousLevel p hp) z.re := by
    dsimp only [g, f, precedingGap]
    ring
  rw [hreference] at hnum
  apply hbound.trans (Real.exp_le_exp.mpr ?_)
  convert hnum using 1 <;> dsimp only [d, g] <;> ring

#print axioms exists_bounded_fringe_weighted_bound_of_ratio_clockWithin
#print axioms exists_bounded_central_weighted_bound_of_ratio_clockWithin
#print axioms exists_large_central_weighted_bound_of_ratio_clockWithin
#print axioms separation_bounded_slope_suppression_explicit_clockWithin
#print axioms separation_large_slope_central_explicit_clockWithin

end Hilbert16.CleanRoom
