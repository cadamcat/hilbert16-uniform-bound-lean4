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
import Hilbert16.Separation.HeightOptimization
/-!
The bounded-slope source ratio permits a weight proportional to exp(g)/g',
while the central large-slope ratio permits an exponential weight in g.
These weights give the pointwise reductions of §3, lines 909–957. The safe
left-column height is controlled by its actual reference scale.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The preceding gap has positive speed throughout the proxy domain. -/
theorem precedingGapSpeed_pos_of_proxy_mem (B : CoupledProxyFamily G)
    {i : ι} {a : ℂ} (hp : 0 < p.val) (ha : a ∈ B.domain i) :
    0 < precedingGapSpeed (A.test i).path p hp a.re := by
  obtain ⟨sign, j, _, hband, _⟩ := ha
  have hlevels : previousLevel p hp < p := by
    change p.val - 1 < p.val
    omega
  exact sub_pos.mpr ((B.narrowing i).geometry.real_rate_order sign j
    (previousLevel p hp) p a.re hband.1 hlevels)

/-- The entire actual left column is bounded by the reference scale at
that same column. -/
theorem leftProxyHeights_le_reference_scale (B : CoupledProxyFamily G)
    {growth : CoupledProxyGrowth G B} (L : CoupledLeftColumns G B growth) (i : ι) :
    sSup (leftProxyHeights B i (L.column i)) ≤
      B.comparison * (A.test i).path.scale p (L.column i) := by
  refine csSup_le (s := leftProxyHeights B i (L.column i)) (L.heights_nonempty i) ?_
  rintro v ⟨z, hz, hcolumn, rfl⟩
  have hbound := B.barrier_bound i z hz
  rw [hcolumn] at hbound
  exact hbound

/-- Bounded fringe slopes permit the actual exp(g)/g' weight with common
ratio constants. The left-height comparison remains explicit. -/
theorem exists_bounded_fringe_weighted_bound (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B)
    {growth : CoupledProxyGrowth G B} {L : CoupledLeftColumns G B growth}
    (weighted : WeightedCoupledEstimate G B L) {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u →
        ratios.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (hp : 0 < p.val) a, a ∈ precedingFringeTargets B i sign hp →
        far.threshold.Ready (A.test i).path a.re →
        precedingSlope (A.test i).path p hp a.re ≤ M → L.column i < a.re →
        sSup (leftProxyHeights B i (L.column i)) ≤ ρ * B.x i a →
        let H := weighted.precision / 2 *
          (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
            precedingGapSpeed (A.test i).path p hp a.re)
        0 < H ∧ ‖B.value i a‖ ≤ Real.exp (weighted.additiveConstant +
          weighted.growthCoefficient * (B.scale i p a).re - (1 - ρ) * H * B.x i a) := by
  obtain ⟨c, hc, far, hfar, hcost⟩ := ratios.bounded_slope ρ M hρ hM
  refine ⟨c, hc, far, hfar, ?_⟩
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

/-- Bounded central slopes permit the same actual exp(g)/g' weight. -/
theorem exists_bounded_central_weighted_bound (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B)
    {growth : CoupledProxyGrowth G B} {L : CoupledLeftColumns G B growth}
    (weighted : WeightedCoupledEstimate G B L) {ρ low high : ℝ}
    (hρ : 0 < ρ) (hlow : 0 < low) (hinterval : low ≤ high) :
    ∃ c : ℝ, 0 < c ∧ ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u →
        ratios.far.threshold.Ready (A.test i).path u) ∧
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
  obtain ⟨c, hc, far, hfar, hcost⟩ :=
    ratios.bounded_central_slope ρ low high hρ hlow hinterval
  refine ⟨c, hc, far, hfar, ?_⟩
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

/-- Large central slopes permit an exponential weight in the actual
preceding logarithmic gap. -/
theorem exists_large_central_weighted_bound (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B)
    {growth : CoupledProxyGrowth G B} {L : CoupledLeftColumns G B growth}
    (weighted : WeightedCoupledEstimate G B L) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u →
        ratios.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        far.threshold.Ready (A.test i).path a.re →
        M ≤ precedingSlope (A.test i).path p hp a.re → L.column i < a.re →
        sSup (leftProxyHeights B i (L.column i)) ≤ ρ * B.x i a →
        let H := weighted.precision / 2 *
          Real.exp (c * precedingGap (A.test i).path p hp a.re)
        0 < H ∧ ‖B.value i a‖ ≤ Real.exp (weighted.additiveConstant +
          weighted.growthCoefficient * (B.scale i p a).re - (1 - ρ) * H * B.x i a) := by
  obtain ⟨M, c, hM, hc, far, hfar, hcost⟩ := ratios.large_slope ρ hρ
  refine ⟨M, c, hM, hc, far, hfar, ?_⟩
  intro i hp a ha hready hslope hleft hleftheight
  let H := weighted.precision / 2 * Real.exp (c * precedingGap (A.test i).path p hp a.re)
  have hH : 0 < H := mul_pos (div_pos weighted.precision_positive zero_lt_two) (Real.exp_pos _)
  refine ⟨hH, ?_⟩
  exact norm_value_le_of_source_ratio B weighted hH hρ.le ha.1 hleft hleftheight
    le_rfl fun sourceSign q z hz hleft_z =>
      hcost i hp a ha hready hslope sourceSign q z hz
        (by linarith [L.commonStart_backstep i, growth.backstep_pos hp, (A.test i).geometry_backstep])

end Hilbert16.Separation

#print axioms Hilbert16.Separation.precedingGapSpeed_pos_of_proxy_mem
#print axioms Hilbert16.Separation.leftProxyHeights_le_reference_scale
#print axioms Hilbert16.Separation.exists_bounded_fringe_weighted_bound
#print axioms Hilbert16.Separation.exists_bounded_central_weighted_bound
#print axioms Hilbert16.Separation.exists_large_central_weighted_bound
