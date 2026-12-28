import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.JoinDecay
/-!
# One comparison threshold pays the seam's reference loss

The original common join-cost lower bound absorbs a fixed multiple of
the same reference logarithm, before any member or collar point is chosen.
Source: 03-separation.tex:270–294,379–411,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Hilbert16.Blueprint

/-- One allowed finite threshold pays the logarithmic cutoff loss by half
of the prescribed positive join precision on every original band domain. -/
theorem leaf_join_reference_loss_threshold {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (D β : ℝ) (hD : 0 ≤ D) (hβ : 0 < β) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
        H.Ready (A.test i).path z.re →
        D * (A.test i).path.referenceLog j z.re ≤ (β / 2) * (A.test i).path.joinCost j z.re := by
  obtain ⟨H, hH, hsmall⟩ := leaf_join_weighted_exponential_decay A
    (β / 2) (half_pos hβ) D hD 1 zero_le_one 1 zero_lt_one
  refine ⟨H, hH, ?_⟩
  intro i sign j z hz hu
  have hs := hsmall i sign j z hz hu
  simp only [one_mul] at hs
  have harg := Real.exp_le_exp.mp (show Real.exp
      (D * (A.test i).path.referenceLog j z.re - (β / 2) * (A.test i).path.joinCost j z.re) ≤
      Real.exp 0 by simpa only [Real.exp_zero] using hs)
  linarith

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
