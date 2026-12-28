import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SlopeSourceWeights
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SourceHeightOptimization
/-!
# Explicit central weights on the same safe cuts

One common target threshold combines the left-height fraction and the
source-ratio threshold. The resulting norm bound retains the actual
gap-speed denominator at bounded slopes and the exponential gap weight
at large slopes, together with the fixed raw-growth term.
Source: 03-separation.tex:921–957,1396–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual narrowed geometry gives positive preceding gap speed. -/
theorem probe_preceding_gap_speed_positive (B : CoupledProxyFamily G)
    (i : ι) (hp : 0 < p.val) {a : ℂ} (ha : a ∈ B.domain i) :
    0 < precedingGapSpeed (A.test i).path p hp a.re := by
  obtain ⟨sign, j, hj, hroom, hstop⟩ := ha
  exact sub_pos.mpr ((B.narrowing i).geometry.real_rate_order sign j
    (previousLevel p hp) p a.re hroom.1 (by change p.val - 1 < p.val; omega))

variable (B : CoupledProxyFamily G) (ratios : CoupledSourceRatios G B)
  (left : ι → ℝ) (C₀ D : ℝ) (T : RateThreshold m)
  (expressions : ∀ e ∈ T.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
  (start : ∀ i, (A.test i).geometry.commonStart + 1 ≤ left i)
  (heights : ∀ i a, a ∈ centralCoupledTargets B i → T.Ready (A.test i).path a.re →
    left i < a.re ∧ sSup (leftProxyHeights B i (left i)) ≤ (1 / 4 : ℝ) * B.x i a)
  (bound : ∀ i H, 0 < H → ∀ a ∈ B.domain i, left i < a.re →
    ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re +
      max (H * sSup (leftProxyHeights B i (left i)))
        (sSup (weightedSourceHeights B i (left i) H G.sourcePrecision)) - H * B.x i a))

include ratios left T expressions start heights bound

/-- A single choice of constants and threshold gives the bounded central
slope weight at every member and target. The raw-growth term stays explicit. -/
theorem probe_bounded_central_weighted_bound (low high : ℝ)
    (hlow : 0 < low) (horder : low ≤ high) :
    ∃ c : ℝ, 0 < c ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        H.Ready (A.test i).path a.re →
        low ≤ precedingSlope (A.test i).path p hp a.re →
        precedingSlope (A.test i).path p hp a.re ≤ high →
        ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re - (3 / 4 : ℝ) *
          (G.sourcePrecision / 2 * (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
            precedingGapSpeed (A.test i).path p hp a.re)) * B.x i a) := by
  obtain ⟨c, hc, far, hfar, hsource⟩ :=
    probe_bounded_central_source_weights B ratios (1 / 4) low high (by norm_num) hlow horder
  let H : RateThreshold m := ⟨T.comparisons ++ far.threshold.comparisons⟩
  refine ⟨c, hc, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact expressions e he
    · exact far.expressions e he
  · intro i hp a ha hr hlo hhi
    have hT : T.Ready (A.test i).path a.re := fun e he => hr e (List.mem_append_left _ he)
    have hF : far.threshold.Ready (A.test i).path a.re := fun e he => hr e (List.mem_append_right _ he)
    have hleft := heights i a ha hT
    let weight := G.sourcePrecision / 2 *
      (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re)
    have hw : 0 < weight := mul_pos (by linarith [G.sourcePrecision_positive])
      (div_pos (mul_pos hc (Real.exp_pos _)) (probe_preceding_gap_speed_positive B i hp ha.1))
    have hs := hsource i hp a ha hF hlo hhi G.sourcePrecision weight (left i)
      (start i) G.sourcePrecision_positive hw le_rfl
    have hnorm := probe_weighted_norm_of_heights B i a (1 / 4) weight
      G.sourcePrecision (left i) C₀ D hw hleft.2 hs (bound i weight hw a ha.1 hleft.1)
    simpa only [weight, show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num] using hnorm

/-- Large central slopes allow one exponential gap weight with common
constants and a common target threshold, on the unchanged safe cuts. -/
theorem probe_large_central_weighted_bound :
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        H.Ready (A.test i).path a.re →
        M ≤ precedingSlope (A.test i).path p hp a.re →
        ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re - (3 / 4 : ℝ) *
          (G.sourcePrecision / 2 * Real.exp (c * precedingGap (A.test i).path p hp a.re)) * B.x i a) := by
  obtain ⟨M, c, hM, hc, far, hfar, hsource⟩ :=
    probe_large_central_source_weights B ratios (1 / 4) (by norm_num)
  let H : RateThreshold m := ⟨T.comparisons ++ far.threshold.comparisons⟩
  refine ⟨M, c, hM, hc, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact expressions e he
    · exact far.expressions e he
  · intro i hp a ha hr hslope
    have hT : T.Ready (A.test i).path a.re := fun e he => hr e (List.mem_append_left _ he)
    have hF : far.threshold.Ready (A.test i).path a.re := fun e he => hr e (List.mem_append_right _ he)
    have hleft := heights i a ha hT
    let weight := G.sourcePrecision / 2 * Real.exp (c * precedingGap (A.test i).path p hp a.re)
    have hw : 0 < weight := mul_pos (by linarith [G.sourcePrecision_positive]) (Real.exp_pos _)
    have hs := hsource i hp a ha hF hslope G.sourcePrecision weight (left i)
      (start i) G.sourcePrecision_positive hw le_rfl
    have hnorm := probe_weighted_norm_of_heights B i a (1 / 4) weight
      G.sourcePrecision (left i) C₀ D hw hleft.2 hs (bound i weight hw a ha.1 hleft.1)
    simpa only [weight, show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num] using hnorm

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
