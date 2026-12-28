import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NarrowingStartColumns.Part1
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.BoundedSlopeSuppression.FringeLeftHeights
import Hilbert16.PackageProofs.BoundedSlopeSuppression.LeftHeights
import Hilbert16.PackageProofs.BoundedSlopeSuppression.QuarterWeights
import Hilbert16.PackageProofs.BoundedSlopeSuppression.SlopeWeights
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.LargeSlopeCentral.ExponentialGap
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.PackageProofs.WideRectangleUpgrade.TransitionParameters

/-!
# `Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade`, part 1

Lines 30–295 of `Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade`, split so that the modules of the development form an acyclic import graph.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The bounded-slope consequence retains all slopes down to zero; central
estimates are uniform on every fixed compact positive slope interval.
Source: 03-separation.tex:921–942. -/
structure BoundedSlopeSuppression (G : CoupledFamily A E p ell) (B : CoupledProxyFamily G) where
  fringe : ∀ M : ℝ, 0 < M → ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∃ H : CoupledFarThreshold G,
      ∀ i sign (hp : 0 < p.val) z, z ∈ precedingFringeTargets B i sign hp →
        (A.test i).workingAnchor ≤ z.re → H.threshold.Ready (A.test i).path z.re →
        precedingSlope (A.test i).path p hp z.re ≤ M →
        ‖B.value i z‖ ≤ K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re)
  central : ∀ low high : ℝ, 0 < low → low ≤ high → ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∃ H : CoupledFarThreshold G,
      ∀ i (hp : 0 < p.val) z, z ∈ centralCoupledTargets B i →
        (A.test i).workingAnchor ≤ z.re → H.threshold.Ready (A.test i).path z.re →
        low ≤ precedingSlope (A.test i).path p hp z.re →
        precedingSlope (A.test i).path p hp z.re ≤ high →
        ‖B.value i z‖ ≤ K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re)

/-- The first large-slope estimate is central and has a smaller exponential
scale than the eventual preceding-fringe estimate.
Source: 03-separation.tex:944–957. -/
structure LargeSlopeCentralSuppression (G : CoupledFamily A E p ell)
    (B : CoupledProxyFamily G) where
  slopeThreshold : ℝ
  slopeThreshold_positive : 0 < slopeThreshold
  precision : ℝ
  precision_positive : 0 < precision
  far : CoupledFarThreshold G
  bound : ∀ i (hp : 0 < p.val) z, z ∈ centralCoupledTargets B i →
    (A.test i).workingAnchor ≤ z.re → far.threshold.Ready (A.test i).path z.re →
    slopeThreshold ≤ precedingSlope (A.test i).path p hp z.re →
    ‖B.value i z‖ ≤ Real.exp
      (-Real.exp (precision * (A.test i).path.referenceLog (previousLevel p hp) z.re))

/-- The upgrade concerns the actual outer raw packet at its selected prefix,
through the more vertical collar and its entire subsequent owning fringe.
It is asserted a fixed distance `anchorMargin` beyond each member's working
anchor: the rectangle around a target has a short left extension and its
left and horizontal edges use the central estimate left of the target, which
the slope estimates supply only beyond the anchor; every farther point is a
target for its own anchor.
Source: 03-separation.tex:901–907,959–977,1038–1058,1396–1407. -/
structure PrecedingTransitionUpgrade (G : CoupledFamily A E p ell)
    (B : CoupledProxyFamily G) where
  constant : ℝ
  constant_positive : 0 < constant
  precision : ℝ
  precision_positive : 0 < precision
  anchorMargin : ℝ
  anchorMargin_nonnegative : 0 ≤ anchorMargin
  far : CoupledFarThreshold G
  bound : ∀ i sign (hp : 0 < p.val) z,
    z ∈ precedingFringeTargets B i sign hp →
    (A.test i).workingAnchor + anchorMargin ≤ z.re →
    far.threshold.Ready (A.test i).path z.re →
    ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
      constant * Real.exp (-precision * (A.test i).path.joinCost (previousLevel p hp) z.re)

/-- The paths of the members follow the free continuation rules at a free
preceding node. Source: 02-flags.tex:288–336,389–392; 03-separation.tex:959–977. -/
def ControlledPacketTests.PrecedingFreeRules
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (p : Fin m) : Prop :=
  ∀ (i : ι) (hp : 0 < p.val) (t : Fin k),
    F.freeNode t = previousLevel p hp →
    ∃ (seq : FlagSequence F) (q : ℕ) (backstep : ℝ) (tuning : Fin k → ℝ),
      FreeNodeRule seq q (A.test i).path backstep tuning t

namespace Packages

/-- The bounded-slope source ratio pays a weight of order exp(g)/g', giving
suppression on the preceding fringe and on compact positive central slopes.
Source: 03-separation.tex:909–942,1401–1407. -/
theorem separation_bounded_slope_suppression (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (L : CoupledLeftColumns G B growth)
    (weighted : WeightedCoupledEstimate G B L) :
    Nonempty (BoundedSlopeSuppression G B) := by
  refine ⟨{ fringe := ?_, central := ?_ }⟩
  · intro M hM
    obtain ⟨c, hc, ratioFar, hratioReady, hratio⟩ :=
      Hilbert16.PackageProofs.BoundedSlopeSuppression.exists_bounded_fringe_weighted_bound B ratios weighted (ρ := 1 / 4) (by norm_num) hM
    obtain ⟨leftFar, _, hleft⟩ :=
      Hilbert16.PackageProofs.BoundedSlopeSuppression.exists_bounded_fringe_left_height_fraction Q B ratios L (ρ := 1 / 4) (by norm_num) hM
    let cWeight := weighted.precision / 2 * c
    have hcWeight : 0 < cWeight := mul_pos (div_pos weighted.precision_positive zero_lt_two) hc
    let base := Hilbert16.PackageProofs.SourceRatios.combineCoupledFarThreshold ratioFar leftFar
    obtain ⟨far, hbase, hfloor⟩ := Hilbert16.PackageProofs.BoundedSlopeSuppression.exists_bounded_weight_floor Q B base
      (D := 4 * weighted.growthCoefficient * ratios.comparison) hcWeight
      (mul_pos (mul_pos (by norm_num) weighted.growthCoefficient_positive) ratios.comparison_positive)
    refine ⟨Real.exp weighted.additiveConstant, (cWeight / ratios.comparison) / 2,
      Real.exp_pos _, div_pos (div_pos hcWeight ratios.comparison_positive) zero_lt_two, far, ?_⟩
    intro i sign hp z hz hanchor hready hslope
    have hboth := Hilbert16.PackageProofs.SourceRatios.combineCoupledFarThreshold_ready (hbase i z.re hready)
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
      Hilbert16.PackageProofs.BoundedSlopeSuppression.growth_le_weight_quarter weighted.growthCoefficient_positive.le (B.positive i z hdom).le
        hscale hfloorValue
    have hcost := Hilbert16.PackageProofs.BoundedSlopeSuppression.bounded_fringe_weight_mul_barrier_ge_joinCost B ratios hp hcWeight hz hratioPoint
    rw [hweight] at hcost
    exact hbound.trans (Hilbert16.PackageProofs.BoundedSlopeSuppression.exp_weighted_quarter_le hgrowth hcost)
  · intro low high hlow hinterval
    obtain ⟨c, hc, ratioFar, hratioReady, hratio⟩ :=
      Hilbert16.PackageProofs.BoundedSlopeSuppression.exists_bounded_central_weighted_bound B ratios weighted (ρ := 1 / 4)
        (by norm_num) hlow hinterval
    obtain ⟨leftFar, _, hleft⟩ := Hilbert16.PackageProofs.BoundedSlopeSuppression.exists_central_left_height_fraction B ratios L
      (ρ := 1 / 4) (by norm_num)
    let cWeight := weighted.precision / 2 * c
    have hcWeight : 0 < cWeight := mul_pos (div_pos weighted.precision_positive zero_lt_two) hc
    let base := Hilbert16.PackageProofs.SourceRatios.combineCoupledFarThreshold ratioFar leftFar
    obtain ⟨far, hbase, hfloor⟩ := Hilbert16.PackageProofs.BoundedSlopeSuppression.exists_bounded_weight_floor Q B base
      (D := 4 * weighted.growthCoefficient * (B.comparison * ratios.comparison)) hcWeight
      (mul_pos (mul_pos (by norm_num) weighted.growthCoefficient_positive)
        (mul_pos B.comparison_positive ratios.comparison_positive))
    refine ⟨Real.exp weighted.additiveConstant, (cWeight / ratios.comparison) / 2,
      Real.exp_pos _, div_pos (div_pos hcWeight ratios.comparison_positive) zero_lt_two, far, ?_⟩
    intro i hp z hz hanchor hready hslopeLow hslopeHigh
    have hboth := Hilbert16.PackageProofs.SourceRatios.combineCoupledFarThreshold_ready (hbase i z.re hready)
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
      Hilbert16.PackageProofs.BoundedSlopeSuppression.growth_le_weight_quarter weighted.growthCoefficient_positive.le (B.positive i z hz.1).le
        hscale hfloorValue
    have hcost := Hilbert16.PackageProofs.BoundedSlopeSuppression.bounded_central_weight_mul_barrier_ge_joinCost B ratios hp hcWeight hz hratioPoint
    rw [hweight] at hcost
    exact hbound.trans (Hilbert16.PackageProofs.BoundedSlopeSuppression.exp_weighted_quarter_le hgrowth hcost)

/-- Exponentially large permissible weights give the central large-slope
suppression, uniformly for the controlled finite request.
Source: 03-separation.tex:944–957,1401–1407. -/
theorem separation_large_slope_central (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (L : CoupledLeftColumns G B growth)
    (weighted : WeightedCoupledEstimate G B L) :
    Nonempty (LargeSlopeCentralSuppression G B) := by
  obtain ⟨M, c, hM, hc, ratioFar, hratioReady, hratio⟩ :=
    Hilbert16.PackageProofs.BoundedSlopeSuppression.exists_large_central_weighted_bound B ratios weighted (ρ := 1 / 4) (by norm_num)
  obtain ⟨leftFar, _, hleft⟩ := Hilbert16.PackageProofs.BoundedSlopeSuppression.exists_central_left_height_fraction B ratios L
    (ρ := 1 / 4) (by norm_num)
  let d := weighted.precision / 2
  have hd : 0 < d := div_pos weighted.precision_positive zero_lt_two
  obtain ⟨δ, T, hδ, _, hnumeric⟩ := Hilbert16.PackageProofs.LargeSlopeCentral.exists_exponential_gap_gain
    weighted.additiveConstant_nonnegative
    (b := weighted.growthCoefficient * B.comparison)
    hc hd ratios.comparison_positive
  let base := Hilbert16.PackageProofs.SourceRatios.combineCoupledFarThreshold ratioFar leftFar
  let far := Hilbert16.PackageProofs.HolomorphicProxies.enlargeCoupledFarThreshold base T
  refine ⟨{
    slopeThreshold := M
    slopeThreshold_positive := hM
    precision := δ
    precision_positive := hδ
    far := far
    bound := ?_
  }⟩
  intro i hp z hz hanchor hready hslope
  have hboth := Hilbert16.PackageProofs.SourceRatios.combineCoupledFarThreshold_ready (Hilbert16.PackageProofs.HolomorphicProxies.raiseComparisonThreshold_ready_base hready)
  obtain ⟨hcolumn, hheight⟩ := hleft i z hz hanchor hboth.2
  obtain ⟨_, hbound⟩ := hratio i hp z hz hboth.1 hslope hcolumn hheight
  have hratioPoint := hratioReady i z.re hboth.1
  let f := (A.test i).path.referenceLog p z.re
  let g := precedingGap (A.test i).path p hp z.re
  obtain ⟨ef, hef, hexprf⟩ := A.logarithm_comparisons p
  have hf := Hilbert16.PackageProofs.HolomorphicProxies.raiseComparisonThreshold_level hready hef
  rw [hexprf] at hf
  change T ≤ f at hf
  have hlevels : previousLevel p hp < p := by change p.val - 1 < p.val; omega
  obtain ⟨eg, heg, hexprg⟩ := A.gap_comparisons (previousLevel p hp) p hlevels
  have hg := Hilbert16.PackageProofs.HolomorphicProxies.raiseComparisonThreshold_level hready heg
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

/-- Pull back a wide rectangle by the preceding holomorphic logarithm, stop
at a bounded-slope column if necessary, and use its hyperbolic-sine harmonic
weight to obtain the full preceding-transition upgrade. The proxy domain
reaches back to the working anchor (it contains the safe left column of the
weighted estimate), so every target has an admissible earlier column.
Source: 03-separation.tex:799–817,959–1058,1401–1407. -/
theorem separation_wide_rectangle_upgrade (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B)
    (bounded : BoundedSlopeSuppression G B) (central : LargeSlopeCentralSuppression G B)
    (hstart : ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor)
    (hrule : A.PrecedingFreeRules p) :
    Nonempty (PrecedingTransitionUpgrade G B) := by
  obtain ⟨K, c, margin, hK, hc, hmargin, far, hbound⟩ :=
    Hilbert16.PackageProofs.WideRectangleUpgrade.exists_preceding_transition_upgrade_parameters
      Q B bounded.fringe bounded.central central.precision central.slopeThreshold
      central.precision_positive central.far central.bound hstart hrule
  exact ⟨{
    constant := K
    constant_positive := hK
    precision := c
    precision_positive := hc
    anchorMargin := margin
    anchorMargin_nonnegative := hmargin
    far := far
    bound := hbound
  }⟩

end Packages

/-- The weighted estimate supplies both slope regimes to the rectangle
transfer, so its final output is an actual raw-packet upgrade. -/
theorem separation_upgrade_from_weighted (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (L : CoupledLeftColumns G B growth)
    (weighted : WeightedCoupledEstimate G B L)
    (hrule : A.PrecedingFreeRules p) :
    Nonempty (PrecedingTransitionUpgrade G B) := by
  let bounded := (Packages.separation_bounded_slope_suppression G Q S B growth ratios L weighted).some
  let central := (Packages.separation_large_slope_central G Q S B growth ratios L weighted).some
  exact Packages.separation_wide_rectangle_upgrade G Q S B growth ratios bounded central
    (narrowing_commonStart_le_anchor L) hrule
