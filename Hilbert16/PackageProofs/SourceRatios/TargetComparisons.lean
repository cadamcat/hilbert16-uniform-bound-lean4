import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceRatios.CentralComparisons
import Hilbert16.PackageProofs.SourceRatios.FringeComparisons
import Hilbert16.PackageProofs.SourceRatios.PrecedingTargets
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
import Hilbert16.PackageProofs.SourceRatios.Targets
/-!
# Common central and preceding fringe comparisons

Source: 03-separation.tex:529–557,556–650.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Target comparisons `x_a ≍ Re Z_n(s_a) ≍ e^{f_n(u_a)} r_0/(1+r_0)` on the
preceding fringe, and `x_a ≍ e^{f_n(u_a)}` at central targets.
Source: 03-separation.tex:529–534, proof 556–650. -/
theorem exists_proxy_target_comparisons (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u →
        B.far.threshold.Ready (A.test i).path u) ∧
      ∃ comparison : ℝ, 0 < comparison ∧
        (∀ i sign (hp : 0 < p.val) a,
          a ∈ precedingFringeTargets B i sign hp → far.threshold.Ready (A.test i).path a.re →
          let r := precedingSlope (A.test i).path p hp a.re
          let expected := (A.test i).path.scale p a.re * r / (1 + r)
          expected / comparison ≤ B.x i a ∧ B.x i a ≤ comparison * expected ∧
            (B.scale i p a).re / comparison ≤ B.x i a ∧
              B.x i a ≤ comparison * (B.scale i p a).re) ∧
        ∀ i a, a ∈ centralCoupledTargets B i →
          far.threshold.Ready (A.test i).path a.re →
          (A.test i).path.scale p a.re / comparison ≤ B.x i a ∧
            B.x i a ≤ comparison * (A.test i).path.scale p a.re := by
  obtain ⟨far₁, h₁, c₁, hc₁, hfringe⟩ := exists_proxy_fringe_comparisons Q B
  obtain ⟨far₂, _, c₂, hc₂, hcentral⟩ := exists_proxy_central_comparisons B
  refine ⟨combineCoupledFarThreshold far₁ far₂,
    fun i u h => h₁ i u (combineCoupledFarThreshold_ready h).1, max c₁ c₂,
    lt_max_of_lt_left hc₁, ?_, ?_⟩
  · intro i sign hp a ha hready
    exact hfringe (max c₁ c₂) (le_max_left _ _) i sign hp a ha
      (combineCoupledFarThreshold_ready hready).1
  · intro i a ha hready
    obtain ⟨hlow, hhigh⟩ := hcentral i a ha (combineCoupledFarThreshold_ready hready).2
    have hs : 0 < (A.test i).path.scale p a.re := Real.exp_pos _
    exact ⟨(div_le_div_of_nonneg_left hs.le hc₂ (le_max_right _ _)).trans hlow,
      hhigh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)⟩

end Hilbert16.PackageProofs.SourceRatios
