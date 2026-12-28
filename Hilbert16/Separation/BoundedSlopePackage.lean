import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.BoundedSlopeSuppression.QuarterWeights
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.LargeSlopeCentral.ExponentialGap
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.PackageProofs.WideRectangleUpgrade.TransitionParameters
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.FringeLeftHeights
import Hilbert16.Separation.LeftHeights
import Hilbert16.Separation.SlopeWeights
/-!
Bounded slopes give exponential suppression by the preceding join cost.
The safe column and source ratios are fixed before the target-dependent
weight is chosen. This proves the bounded-slope estimate of §3,
lines 909–943 and 1401–1407.
-/

open Set Hilbert16.Separation

namespace Hilbert16.Separation

private theorem growth_le_weight_quarter {D s C H x : ℝ}
    (hD : 0 ≤ D) (hx : 0 ≤ x) (hs : s ≤ C * x) (hH : 4 * D * C ≤ H) :
    D * s ≤ H * x / 4 := by
  have hfirst := mul_le_mul_of_nonneg_left hs hD
  have hsecond := mul_le_mul_of_nonneg_right hH hx
  nlinarith only [hfirst, hsecond]

private theorem exp_weighted_quarter_le {A G H x d J : ℝ}
    (hgrowth : G ≤ H * x / 4) (hcost : d * J ≤ H * x) :
    Real.exp (A + G - (1 - (1 / 4 : ℝ)) * H * x) ≤
      Real.exp A * Real.exp (-(d / 2) * J) := by
  calc
    _ ≤ Real.exp (A - (d / 2) * J) := Real.exp_le_exp.mpr (by nlinarith only [hgrowth, hcost])
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add, neg_mul]

end Hilbert16.Separation

namespace Hilbert16.Blueprint.Packages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The actual bounded-slope source ratios and weighted estimate give
preceding-cost suppression on fringes and compact positive central slopes. -/
theorem separation_bounded_slope_suppression_proof (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (L : CoupledLeftColumns G B growth)
    (weighted : WeightedCoupledEstimate G B L) :
    Nonempty (BoundedSlopeSuppression G B) := by
  refine ⟨{ fringe := ?_, central := ?_ }⟩
  · intro M hM
    obtain ⟨c, hc, ratioFar, hratioReady, hratio⟩ :=
      exists_bounded_fringe_weighted_bound B ratios weighted (ρ := 1 / 4) (by norm_num) hM
    obtain ⟨leftFar, _, hleft⟩ :=
      exists_bounded_fringe_left_height_fraction Q B ratios L (ρ := 1 / 4) (by norm_num) hM
    let cWeight := weighted.precision / 2 * c
    have hcWeight : 0 < cWeight := mul_pos (div_pos weighted.precision_positive zero_lt_two) hc
    let base := combineCoupledFarThreshold ratioFar leftFar
    obtain ⟨far, hbase, hfloor⟩ := exists_bounded_weight_floor Q B base
      (D := 4 * weighted.growthCoefficient * ratios.comparison) hcWeight
      (mul_pos (mul_pos (by norm_num) weighted.growthCoefficient_positive) ratios.comparison_positive)
    refine ⟨Real.exp weighted.additiveConstant, (cWeight / ratios.comparison) / 2,
      Real.exp_pos _, div_pos (div_pos hcWeight ratios.comparison_positive) zero_lt_two, far, ?_⟩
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
      growth_le_weight_quarter weighted.growthCoefficient_positive.le (B.positive i z hdom).le
        hscale hfloorValue
    have hcost := bounded_fringe_weight_mul_barrier_ge_joinCost B ratios hp hcWeight hz hratioPoint
    rw [hweight] at hcost
    exact hbound.trans (exp_weighted_quarter_le hgrowth hcost)
  · intro low high hlow hinterval
    obtain ⟨c, hc, ratioFar, hratioReady, hratio⟩ :=
      exists_bounded_central_weighted_bound B ratios weighted (ρ := 1 / 4)
        (by norm_num) hlow hinterval
    obtain ⟨leftFar, _, hleft⟩ := exists_central_left_height_fraction B ratios L
      (ρ := 1 / 4) (by norm_num)
    let cWeight := weighted.precision / 2 * c
    have hcWeight : 0 < cWeight := mul_pos (div_pos weighted.precision_positive zero_lt_two) hc
    let base := combineCoupledFarThreshold ratioFar leftFar
    obtain ⟨far, hbase, hfloor⟩ := exists_bounded_weight_floor Q B base
      (D := 4 * weighted.growthCoefficient * (B.comparison * ratios.comparison)) hcWeight
      (mul_pos (mul_pos (by norm_num) weighted.growthCoefficient_positive)
        (mul_pos B.comparison_positive ratios.comparison_positive))
    refine ⟨Real.exp weighted.additiveConstant, (cWeight / ratios.comparison) / 2,
      Real.exp_pos _, div_pos (div_pos hcWeight ratios.comparison_positive) zero_lt_two, far, ?_⟩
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
      growth_le_weight_quarter weighted.growthCoefficient_positive.le (B.positive i z hz.1).le
        hscale hfloorValue
    have hcost := bounded_central_weight_mul_barrier_ge_joinCost B ratios hp hcWeight hz hratioPoint
    rw [hweight] at hcost
    exact hbound.trans (exp_weighted_quarter_le hgrowth hcost)

end Hilbert16.Blueprint.Packages

#print axioms Hilbert16.Blueprint.Packages.separation_bounded_slope_suppression_proof
