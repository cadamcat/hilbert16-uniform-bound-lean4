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
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SourceHeightOptimization
/-!
# Source weights in the original slope regimes

The same full source set is controlled on preceding fringes for bounded
slopes, on central targets for bounded positive slopes, and on central
targets for large slopes. All constants precede the member and weight.
Source: 03-separation.tex:522–550,921–957,1396–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Bounded preceding-fringe slopes pay the entire weighted source set. -/
theorem probe_bounded_fringe_source_weights (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (ρ M : ℝ) (hρ : 0 < ρ) (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u →
        ratios.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (hp : 0 < p.val) a, a ∈ precedingFringeTargets B i sign hp →
        far.threshold.Ready (A.test i).path a.re →
        precedingSlope (A.test i).path p hp a.re ≤ M →
        ∀ precision H left : ℝ, (A.test i).geometry.commonStart + 1 ≤ left →
          0 < precision → 0 < H →
          H ≤ precision / 2 * (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
            precedingGapSpeed (A.test i).path p hp a.re) →
          sSup (weightedSourceHeights B i left H precision) ≤ ρ * H * B.x i a := by
  obtain ⟨c, hc, far, hfar, hratio⟩ := ratios.bounded_slope ρ M hρ hM
  refine ⟨c, hc, far, hfar, ?_⟩
  intro i sign hp a ha hready hslope precision H left hstart hprecision hH hweight
  exact probe_weighted_source_sup_of_ratio B i a ⟨sign, ha.1⟩ ρ
    (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
      precedingGapSpeed (A.test i).path p hp a.re) H precision left hρ hH hprecision hweight
    fun sourceSign q z hz hleft =>
      hratio i sign hp a ha hready hslope sourceSign q z hz (hstart.trans hleft.le)

/-- Central targets in a compact positive slope interval use the same
ratio with its gap-speed denominator unchanged. -/
theorem probe_bounded_central_source_weights (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (ρ low high : ℝ)
    (hρ : 0 < ρ) (hlow : 0 < low) (horder : low ≤ high) :
    ∃ c : ℝ, 0 < c ∧ ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u →
        ratios.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        far.threshold.Ready (A.test i).path a.re →
        low ≤ precedingSlope (A.test i).path p hp a.re →
        precedingSlope (A.test i).path p hp a.re ≤ high →
        ∀ precision H left : ℝ, (A.test i).geometry.commonStart + 1 ≤ left →
          0 < precision → 0 < H →
          H ≤ precision / 2 * (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
            precedingGapSpeed (A.test i).path p hp a.re) →
          sSup (weightedSourceHeights B i left H precision) ≤ ρ * H * B.x i a := by
  obtain ⟨c, hc, far, hfar, hratio⟩ := ratios.bounded_central_slope ρ low high hρ hlow horder
  refine ⟨c, hc, far, hfar, ?_⟩
  intro i hp a ha hready hlo hhi precision H left hstart hprecision hH hweight
  exact probe_weighted_source_sup_of_ratio B i a ha.1 ρ
    (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
      precedingGapSpeed (A.test i).path p hp a.re) H precision left hρ hH hprecision hweight
    fun sourceSign q z hz hleft =>
      hratio i hp a ha hready hlo hhi sourceSign q z hz (hstart.trans hleft.le)

/-- Large slopes allow an exponential gap weight at central targets. -/
theorem probe_large_central_source_weights (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u →
        ratios.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        far.threshold.Ready (A.test i).path a.re →
        M ≤ precedingSlope (A.test i).path p hp a.re →
        ∀ precision H left : ℝ, (A.test i).geometry.commonStart + 1 ≤ left →
          0 < precision → 0 < H →
          H ≤ precision / 2 * Real.exp (c * precedingGap (A.test i).path p hp a.re) →
          sSup (weightedSourceHeights B i left H precision) ≤ ρ * H * B.x i a := by
  obtain ⟨M, c, hM, hc, far, hfar, hratio⟩ := ratios.large_slope ρ hρ
  refine ⟨M, c, hM, hc, far, hfar, ?_⟩
  intro i hp a ha hready hslope precision H left hstart hprecision hH hweight
  exact probe_weighted_source_sup_of_ratio B i a ha.1 ρ
    (Real.exp (c * precedingGap (A.test i).path p hp a.re)) H precision left
      hρ hH hprecision hweight fun sign q z hz hleft =>
        hratio i hp a ha hready hslope sign q z hz (hstart.trans hleft.le)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
