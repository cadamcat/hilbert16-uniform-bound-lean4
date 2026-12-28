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
import Hilbert16.CleanRoom.Calculus.AbsoluteBoundedJoinRatios
import Hilbert16.CleanRoom.Calculus.AbsoluteCentralComparisons
import Hilbert16.CleanRoom.Calculus.AbsoluteCentralJoinRatios
import Hilbert16.CleanRoom.Calculus.AbsoluteCutoffGtBounded
import Hilbert16.CleanRoom.Calculus.AbsoluteFringeComparisons
import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.Separation.BoundedSlopePackage
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffGtSmall
import Hilbert16.Separation.FringeLeftHeights
import Hilbert16.Separation.HeightOptimization
import Hilbert16.Separation.LeftHeights
import Hilbert16.Separation.SlopeWeights
/-! # Bounded-slope suppression with the rates displayed

A record of bounded-slope suppression whose rates are given functions of the slope bounds
(`ExplicitBoundedSuppression`), which gives the Blueprint record (`ExplicitBoundedSuppression.toSuppression`); the
weighted bounds for any bounded-slope source ratio with a given factor (`exists_bounded_fringe_weighted_bound_of_ratio`,
`exists_bounded_central_weighted_bound_of_ratio`); and the suppression from the displayed source ratios
(`separation_bounded_slope_suppression_explicit`): the rate at the slope bound `M` is
`weighted.precision / 2 * boundedSlopeFactor σ comparison (1/4) M (Σ ε) e / ratios.comparison / 2`. It reads the
weighted precision, the source precision, the barrier comparison, the sum of the angles, a lower bound of the angles and
the comparison of the ratios; no constant of the members' geometries.
Source: `03-separation.tex:535–543, 909–943, 1401–1407`. -/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The displayed bounded-slope factor is positive. -/
theorem boundedSlopeFactor_pos {σ comparison ρ M εs e : ℝ} (hσ : 0 < σ) (hεs : 0 ≤ εs) (he : 0 < e) :
    0 < boundedSlopeFactor σ comparison ρ M εs e := by
  unfold boundedSlopeFactor boundedJoinFactor boundedCutoffGtFactor
  have := cutoffGtSmallConstant_pos (half_pos he)
  positivity

/-- The displayed bounded central-slope factor is positive. -/
theorem boundedCentralSlopeFactor_pos {σ comparison ρ M εs e : ℝ} (hσ : 0 < σ) (hεs : 0 ≤ εs) (he : 0 < e) :
    0 < boundedCentralSlopeFactor σ comparison ρ M εs e := by
  unfold boundedCentralSlopeFactor boundedCentralJoinFactor boundedCutoffGtFactor
  have := cutoffGtSmallConstant_pos (half_pos he)
  positivity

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

/-- Bounded-slope suppression with its rates given as functions of the slope bounds: on preceding fringes with slope
at most `M` at the rate `fringeRate M`, on central targets with slope in `[low, high]` at the rate
`centralRate low high`. Source: `03-separation.tex:909–943`. -/
structure ExplicitBoundedSuppression (G : CoupledFamily A E p ell) (B : CoupledProxyFamily G) where
  fringeRate : ℝ → ℝ
  fringeRate_positive : ∀ M : ℝ, 0 < M → 0 < fringeRate M
  fringe : ∀ M : ℝ, 0 < M → ∃ K : ℝ, 0 < K ∧ ∃ H : CoupledFarThreshold G,
    ∀ i sign (hp : 0 < p.val) z, z ∈ precedingFringeTargets B i sign hp →
      (A.test i).workingAnchor ≤ z.re → H.threshold.Ready (A.test i).path z.re →
      precedingSlope (A.test i).path p hp z.re ≤ M →
      ‖B.value i z‖ ≤ K * Real.exp (-fringeRate M * (A.test i).path.joinCost (previousLevel p hp) z.re)
  centralRate : ℝ → ℝ → ℝ
  centralRate_positive : ∀ low high : ℝ, 0 < low → low ≤ high → 0 < centralRate low high
  central : ∀ low high : ℝ, 0 < low → low ≤ high → ∃ K : ℝ, 0 < K ∧ ∃ H : CoupledFarThreshold G,
    ∀ i (hp : 0 < p.val) z, z ∈ centralCoupledTargets B i →
      (A.test i).workingAnchor ≤ z.re → H.threshold.Ready (A.test i).path z.re →
      low ≤ precedingSlope (A.test i).path p hp z.re →
      precedingSlope (A.test i).path p hp z.re ≤ high →
      ‖B.value i z‖ ≤ K * Real.exp (-centralRate low high * (A.test i).path.joinCost (previousLevel p hp) z.re)

/-- The Blueprint record of bounded-slope suppression. -/
def ExplicitBoundedSuppression.toSuppression {G : CoupledFamily A E p ell} {B : CoupledProxyFamily G}
    (X : ExplicitBoundedSuppression G B) : BoundedSlopeSuppression G B where
  fringe M hM := by
    obtain ⟨K, hK, H, h⟩ := X.fringe M hM
    exact ⟨K, X.fringeRate M, hK, X.fringeRate_positive M hM, H, h⟩
  central low high hlow hlh := by
    obtain ⟨K, hK, H, h⟩ := X.central low high hlow hlh
    exact ⟨K, X.centralRate low high, hK, X.centralRate_positive low high hlow hlh, H, h⟩

/-- Bounded fringe slopes permit the weight `c e^g / g'` for every bounded-slope source ratio with the factor `c`. -/
theorem exists_bounded_fringe_weighted_bound_of_ratio {G : CoupledFamily A E p ell} (B : CoupledProxyFamily G)
    {growth : CoupledProxyGrowth G B} {L : CoupledLeftColumns G B growth}
    (weighted : WeightedCoupledEstimate G B L) {ρ M : ℝ} (hρ : 0 < ρ) (far₀ : CoupledFarThreshold G)
    (c : ℝ) (hc : 0 < c)
    (hbounded : ∃ H : CoupledFarThreshold G,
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
    ∃ far : CoupledFarThreshold G,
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
  obtain ⟨far, hfar, hcost⟩ := hbounded
  refine ⟨far, hfar, ?_⟩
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

/-- Bounded central slopes permit the same weight for every bounded central-slope source ratio with the factor `c`. -/
theorem exists_bounded_central_weighted_bound_of_ratio {G : CoupledFamily A E p ell} (B : CoupledProxyFamily G)
    {growth : CoupledProxyGrowth G B} {L : CoupledLeftColumns G B growth}
    (weighted : WeightedCoupledEstimate G B L) {ρ low high : ℝ}
    (hρ : 0 < ρ) (far₀ : CoupledFarThreshold G) (c : ℝ) (hc : 0 < c)
    (hbounded : ∃ H : CoupledFarThreshold G,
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
    ∃ far : CoupledFarThreshold G,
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
  obtain ⟨far, hfar, hcost⟩ := hbounded
  refine ⟨far, hfar, ?_⟩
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

/-- The displayed bounded-slope source ratios and the weighted estimate give bounded-slope suppression whose rates are
`weighted.precision / 2 * factor / ratios.comparison / 2`, with the displayed factors at `ρ = 1/4`, where `e` is a
common lower bound of the angles. Source: `03-separation.tex:909–943, 1401–1407`. -/
theorem separation_bounded_slope_suppression_explicit (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (L : CoupledLeftColumns G B growth)
    (weighted : WeightedCoupledEstimate G B L)
    (e : ℝ) (he : 0 < e) (heps : ∀ i j, j < p → e ≤ (A.test i).geometry.epsilon j) :
    ∃ X : ExplicitBoundedSuppression G B,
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
    obtain ⟨ratioFar, hratioReady, hratio⟩ :=
      exists_bounded_fringe_weighted_bound_of_ratio B weighted (ρ := 1 / 4) (M := M) (by norm_num) ratios.far c hc
        (exists_bounded_slope_source_ratio_explicit G Q B ratios.far e he heps (1 / 4) M (by norm_num) hM)
    obtain ⟨leftFar, _, hleft⟩ :=
      exists_bounded_fringe_left_height_fraction Q B ratios L (ρ := 1 / 4) (by norm_num) hM
    let cWeight := weighted.precision / 2 * c
    have hcWeight : 0 < cWeight := mul_pos (div_pos weighted.precision_positive zero_lt_two) hc
    let base := combineCoupledFarThreshold ratioFar leftFar
    obtain ⟨far, hbase, hfloor⟩ := exists_bounded_weight_floor Q B base
      (D := 4 * weighted.growthCoefficient * ratios.comparison) hcWeight
      (mul_pos (mul_pos (by norm_num) weighted.growthCoefficient_positive) ratios.comparison_positive)
    refine ⟨Real.exp weighted.additiveConstant, Real.exp_pos _, far, ?_⟩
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
    obtain ⟨ratioFar, hratioReady, hratio⟩ :=
      exists_bounded_central_weighted_bound_of_ratio B weighted (ρ := 1 / 4) (low := low) (high := high)
        (by norm_num) ratios.far c hc
        (exists_bounded_central_slope_source_ratio_explicit G Q B ratios.far e he heps (1 / 4) low high
          (by norm_num) hlow hinterval)
    obtain ⟨leftFar, _, hleft⟩ := exists_central_left_height_fraction B ratios L
      (ρ := 1 / 4) (by norm_num)
    let cWeight := weighted.precision / 2 * c
    have hcWeight : 0 < cWeight := mul_pos (div_pos weighted.precision_positive zero_lt_two) hc
    let base := combineCoupledFarThreshold ratioFar leftFar
    obtain ⟨far, hbase, hfloor⟩ := exists_bounded_weight_floor Q B base
      (D := 4 * weighted.growthCoefficient * (B.comparison * ratios.comparison)) hcWeight
      (mul_pos (mul_pos (by norm_num) weighted.growthCoefficient_positive)
        (mul_pos B.comparison_positive ratios.comparison_positive))
    refine ⟨Real.exp weighted.additiveConstant, Real.exp_pos _, far, ?_⟩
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

#print axioms boundedSlopeFactor_pos
#print axioms boundedCentralSlopeFactor_pos
#print axioms ExplicitBoundedSuppression.toSuppression
#print axioms exists_bounded_fringe_weighted_bound_of_ratio
#print axioms exists_bounded_central_weighted_bound_of_ratio
#print axioms separation_bounded_slope_suppression_explicit

end Hilbert16.CleanRoom
