import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CentralWeightedOptimization
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SlopeSourceWeights
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SourceHeightOptimization
/-!
# Bounded preceding-fringe weights on the actual cuts

The common source-ratio threshold and actual left-height fraction pay both
terms in the weighted estimate. The slope may approach zero; only a fixed
positive upper bound is used to choose the constants.
Source: 03-separation.tex:909–942,1396–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A common bounded-fringe weight pays the full weighted estimate on
every member, retaining its gap-speed denominator and fixed growth term. -/
theorem leaf_bounded_fringe_weighted_bound (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (hp : 0 < p.val)
    (left : ι → ℝ) (C₀ D M : ℝ) (hM : 0 < M) (T : RateThreshold m)
    (expressions : ∀ e ∈ T.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (start : ∀ i, (A.test i).geometry.commonStart + 1 ≤ left i)
    (heights : ∀ i sign a, a ∈ precedingFringeTargets B i sign hp →
      T.Ready (A.test i).path a.re → precedingSlope (A.test i).path p hp a.re ≤ M →
      left i < a.re ∧ sSup (leftProxyHeights B i (left i)) ≤ (1 / 4 : ℝ) * B.x i a)
    (bound : ∀ i H, 0 < H → ∀ a ∈ B.domain i, left i < a.re →
      ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re +
        max (H * sSup (leftProxyHeights B i (left i)))
          (sSup (weightedSourceHeights B i (left i) H G.sourcePrecision)) - H * B.x i a)) :
    ∃ c : ℝ, 0 < c ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign a, a ∈ precedingFringeTargets B i sign hp →
        H.Ready (A.test i).path a.re → precedingSlope (A.test i).path p hp a.re ≤ M →
        ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re - (3 / 4 : ℝ) *
          (G.sourcePrecision / 2 * (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
            precedingGapSpeed (A.test i).path p hp a.re)) * B.x i a) := by
  obtain ⟨c, hc, far, hfar, hsource⟩ :=
    leaf_bounded_fringe_source_weights B ratios (1 / 4) M (by norm_num) hM
  let H : RateThreshold m := ⟨T.comparisons ++ far.threshold.comparisons⟩
  refine ⟨c, hc, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact expressions e he
    · exact far.expressions e he
  · intro i sign a ha hr hslope
    have hT : T.Ready (A.test i).path a.re := fun e he => hr e (List.mem_append_left _ he)
    have hF : far.threshold.Ready (A.test i).path a.re := fun e he => hr e (List.mem_append_right _ he)
    have hleft := heights i sign a ha hT hslope
    have hdomain : a ∈ B.domain i := ⟨sign, ha.1⟩
    let weight := G.sourcePrecision / 2 *
      (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re)
    have hw : 0 < weight := mul_pos (by linarith [G.sourcePrecision_positive])
      (div_pos (mul_pos hc (Real.exp_pos _)) (leaf_preceding_gap_speed_positive B i hp hdomain))
    have hs := hsource i sign hp a ha hF hslope G.sourcePrecision weight (left i)
      (start i) G.sourcePrecision_positive hw le_rfl
    have hnorm := leaf_weighted_norm_of_heights B i a (1 / 4) weight
      G.sourcePrecision (left i) C₀ D hw hleft.2 hs (bound i weight hw a hdomain hleft.1)
    simpa only [weight, show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num] using hnorm

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
