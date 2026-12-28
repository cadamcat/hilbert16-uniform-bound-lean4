import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
import Hilbert16.CleanRoom.Calculus.AngularMeasuredWeightedMaximum
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberBoundedSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalSlopeSuppressionClock
import Hilbert16.CleanRoom.Calculus.TerminalWeightedAuxClock
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.SlopeWeights
/-! # The bounded-slope estimate from measured costs

The weighted maximum on the actual cut uses the individual source
payment. This gives both bounded-slope rates from the prescribed
critical floor and the numerical geometry constants.
Source: 03-separation.tex:799–958,1380–1407.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

open private growth_le_weight_quarter' exp_weighted_quarter_le'
  from Hilbert16.CleanRoom.Calculus.TerminalSlopeSuppressionClock

set_option maxHeartbeats 6000000 in
/-- The measured source ratios give the bounded-slope central and fringe estimates. -/
theorem separation_measured_bounded_slope_suppression_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (L : CoupledLeftColumns G B growth)
    (preliminary : PreliminaryCoupledDecay G B) {v : ℝ}
    (ratiosClock : ClockValuesAtMost ratios.far.threshold v) (proxyClock : ClockValuesAtMost B.far.threshold v)
    (controlClock : ClockValuesAtMost Q.far.threshold v)
    (e : ℝ) (he : 0 < e) (heps : ∀ i j, j < p → e ≤ (A.test i).geometry.epsilon j)
    {d older : ℝ} (hd : 0 < d) (older0 : 0 < older)
    (gain : ∀ i (j r : Fin m) (u : ℝ), j < r → (A.test i).geometry.commonStart < u →
      (A.test i).path.referenceLog r u ≤ (A.test i).path.referenceLog j u →
      older ≤ Real.exp (((A.test i).path.referenceLog j u -
        (A.test i).path.referenceLog r u) / 2))
    (paid : JoinSourceFloorWithGain G d older) :
    ∃ X : ClockedBoundedSuppression G B v,
      (∀ M, X.fringeRate M = (1 / 2 : ℝ) *
        boundedSlopeFactor d B.comparison (1 / 4) M (∑ j, Q.epsilon j) e / ratios.comparison / 2) ∧
      ∀ low high, X.centralRate low high = (1 / 2 : ℝ) *
        boundedCentralSlopeFactor d B.comparison (1 / 4) high (∑ j, Q.epsilon j) e /
          ratios.comparison / 2 := by
  have hεs : 0 ≤ ∑ j, Q.epsilon j := Finset.sum_nonneg fun j _ => (Q.epsilon_positive j).le
  have hw : 0 < (1 / 2 : ℝ) := by norm_num
  obtain ⟨K, _, measured⟩ := exists_measured_value_bound_of_source_ratio Q B growth L preliminary
  refine ⟨{
    fringeRate := fun M => (1 / 2 : ℝ) *
      boundedSlopeFactor d B.comparison (1 / 4) M (∑ j, Q.epsilon j) e / ratios.comparison / 2
    fringeRate_positive := fun M _ => div_pos (div_pos (mul_pos hw
      (boundedSlopeFactor_pos hd hεs he)) ratios.comparison_positive) two_pos
    fringe := ?_
    centralRate := fun _ high => (1 / 2 : ℝ) *
      boundedCentralSlopeFactor d B.comparison (1 / 4) high (∑ j, Q.epsilon j) e /
        ratios.comparison / 2
    centralRate_positive := fun _ _ _ _ => div_pos (div_pos (mul_pos hw
      (boundedCentralSlopeFactor_pos hd hεs he)) ratios.comparison_positive) two_pos
    central := ?_ }, fun _ => rfl, fun _ _ => rfl⟩
  · intro M hM
    set c := boundedSlopeFactor d B.comparison (1 / 4) M (∑ j, Q.epsilon j) e with hcdef
    have hc : 0 < c := boundedSlopeFactor_pos hd hεs he
    obtain ⟨ratioFar, ratioClock, hratioReady, hratio⟩ :=
      exists_bounded_slope_source_ratio_measured_clockWithin_withOlderGain G Q B ratios.far ratiosClock
        proxyClock controlClock e he heps hd older0 gain paid (1 / 4) M (by norm_num) hM
    obtain ⟨leftFar, leftClock, _, hleft⟩ :=
      exists_bounded_fringe_left_height_fraction_clockWithin Q B ratios ratiosClock L (ρ := 1 / 4) (by norm_num) hM
    let cWeight := (1 / 2 : ℝ) * c
    have hcWeight : 0 < cWeight := mul_pos hw hc
    let base := combineCoupledFarThreshold ratioFar leftFar
    obtain ⟨far, farClock, hbase, hfloor⟩ := exists_bounded_weight_floor_clockWithin Q B base
      (clockValuesAtMost_combine ratioClock leftClock)
      (D := 4 * growth.constant * ratios.comparison) hcWeight
      (mul_pos (mul_pos (by norm_num) growth.constant_positive) ratios.comparison_positive)
    refine ⟨Real.exp K, Real.exp_pos _, far, farClock, ?_⟩
    intro i sign hp z hz hanchor hready hslope
    have hboth := combineCoupledFarThreshold_ready (hbase i z.re hready)
    obtain ⟨hcolumn, hheight⟩ := hleft i sign hp z hz hanchor hboth.2 hslope
    have hdom : z ∈ B.domain i := ⟨sign, hz.1⟩
    let H := (1 / 2 : ℝ) *
      (c * Real.exp (precedingGap (A.test i).path p hp z.re) /
        precedingGapSpeed (A.test i).path p hp z.re)
    have hweight : cWeight * Real.exp (precedingGap (A.test i).path p hp z.re) /
        precedingGapSpeed (A.test i).path p hp z.re = H := by dsimp only [H, cWeight]; ring
    have hH : 0 < H := mul_pos hw
      (div_pos (mul_pos hc (Real.exp_pos _)) (precedingGapSpeed_pos_of_proxy_mem B hp hdom))
    have hbound := measured i H (1 / 4) z hH.le (by norm_num) hdom hcolumn hheight (by
      intro sourceSign q w hw hleft_w active hx
      have margin : (A.test i).geometry.commonStart + 1 ≤ w.re := by
        linarith [L.commonStart_backstep i, growth.backstep_pos hp, (A.test i).geometry_backstep]
      have payment := hratio i sign hp z hz hboth.1 hslope sourceSign q w hw margin active hx
      convert div_le_div_of_nonneg_right payment (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> (try dsimp only [H]) <;> ring)
    have hfloorValue := hfloor i hp z hdom hready
    rw [hweight] at hfloorValue
    have hratioPoint := hratioReady i z.re hboth.1
    have hscale : (B.scale i p z).re ≤ ratios.comparison * B.x i z := by
      simpa only [mul_comm] using (div_le_iff₀ ratios.comparison_positive).mp
        (ratios.fringe_comparison i sign hp z hz hratioPoint).2.2.1
    have hgrowth : growth.constant * (B.scale i p z).re ≤ H * B.x i z / 4 :=
      growth_le_weight_quarter' growth.constant_positive.le (B.positive i z hdom).le
        hscale hfloorValue
    have hcost := bounded_fringe_weight_mul_barrier_ge_joinCost B ratios hp hcWeight hz hratioPoint
    rw [hweight] at hcost
    exact hbound.trans (exp_weighted_quarter_le' hgrowth hcost)
  · intro low high hlow hinterval
    set c := boundedCentralSlopeFactor d B.comparison (1 / 4) high (∑ j, Q.epsilon j) e with hcdef
    have hc : 0 < c := boundedCentralSlopeFactor_pos hd hεs he
    obtain ⟨ratioFar, ratioClock, hratioReady, hratio⟩ :=
      exists_bounded_central_slope_source_ratio_measured_clockWithin_withOlderGain G Q B ratios.far ratiosClock
        proxyClock e he heps hd older0 gain paid (1 / 4) low high (by norm_num) hlow hinterval
    obtain ⟨leftFar, leftClock, _, hleft⟩ := exists_central_left_height_fraction_clockWithin B ratios ratiosClock L
      (ρ := 1 / 4) (by norm_num)
    let cWeight := (1 / 2 : ℝ) * c
    have hcWeight : 0 < cWeight := mul_pos hw hc
    let base := combineCoupledFarThreshold ratioFar leftFar
    obtain ⟨far, farClock, hbase, hfloor⟩ := exists_bounded_weight_floor_clockWithin Q B base
      (clockValuesAtMost_combine ratioClock leftClock)
      (D := 4 * growth.constant * (B.comparison * ratios.comparison)) hcWeight
      (mul_pos (mul_pos (by norm_num) growth.constant_positive)
        (mul_pos B.comparison_positive ratios.comparison_positive))
    refine ⟨Real.exp K, Real.exp_pos _, far, farClock, ?_⟩
    intro i hp z hz hanchor hready hslopeLow hslopeHigh
    have hboth := combineCoupledFarThreshold_ready (hbase i z.re hready)
    obtain ⟨hcolumn, hheight⟩ := hleft i z hz hanchor hboth.2
    let H := (1 / 2 : ℝ) *
      (c * Real.exp (precedingGap (A.test i).path p hp z.re) /
        precedingGapSpeed (A.test i).path p hp z.re)
    have hweight : cWeight * Real.exp (precedingGap (A.test i).path p hp z.re) /
        precedingGapSpeed (A.test i).path p hp z.re = H := by dsimp only [H, cWeight]; ring
    have hH : 0 < H := mul_pos hw
      (div_pos (mul_pos hc (Real.exp_pos _)) (precedingGapSpeed_pos_of_proxy_mem B hp hz.1))
    have hbound := measured i H (1 / 4) z hH.le (by norm_num) hz.1 hcolumn hheight (by
      intro sourceSign q w hw hleft_w active hx
      have margin : (A.test i).geometry.commonStart + 1 ≤ w.re := by
        linarith [L.commonStart_backstep i, growth.backstep_pos hp, (A.test i).geometry_backstep]
      have payment := hratio i hp z hz hboth.1 hslopeLow hslopeHigh sourceSign q w hw margin active hx
      convert div_le_div_of_nonneg_right payment (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> (try dsimp only [H]) <;> ring)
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
    have hgrowth : growth.constant * (B.scale i p z).re ≤ H * B.x i z / 4 :=
      growth_le_weight_quarter' growth.constant_positive.le (B.positive i z hz.1).le
        hscale hfloorValue
    have hcost := bounded_central_weight_mul_barrier_ge_joinCost B ratios hp hcWeight hz hratioPoint
    rw [hweight] at hcost
    exact hbound.trans (exp_weighted_quarter_le' hgrowth hcost)

#print axioms separation_measured_bounded_slope_suppression_clockWithin

end Hilbert16.CleanRoom
