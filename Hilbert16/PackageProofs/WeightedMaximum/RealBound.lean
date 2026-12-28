import Mathlib.Topology.Order.Compact
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.WeightedMaximum.SourceBounds
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
import Hilbert16.PackageProofs.WeightedMaximum.WeightedDefect
/-!
# A real-locus bound for each fixed weight

Each member uses its own preliminary constants and starting time at one
order chosen after the weight. Nonnegative scale damping and the original
barrier bound control the tail. A continuous majorant bounds the remaining
compact interval without imposing regularity on an error modulus.
Source: 03-separation.tex:799–806,855–876.
-/

noncomputable section

namespace Hilbert16.PackageProofs.WeightedMaximum

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual weighted modulus preserves both real exponent signs. -/
theorem norm_weightedValue (B : CoupledProxyFamily G) (i : ι) (H D : ℝ) (z : ℂ) :
    ‖weightedValue B i H D z‖ =
      ‖B.value i z‖ * Real.exp (H * B.x i z - D * (B.scale i p z).re) := by
  rw [weightedValue, norm_mul, norm_source_gauge]

/-- A continuous majorant controls the weighted modulus on the original
closure, without requiring the barrier to be regular before the cut. -/
theorem weightedValue_le_continuous_majorant (B : CoupledProxyFamily G)
    (i : ι) (H D : ℝ) (hH : 0 ≤ H) (hD : 0 ≤ D) :
    let majorant : ℂ → ℝ := fun z => ‖B.value i z‖ *
      Real.exp (H * B.comparison * (A.test i).path.scale p z.re + D * ‖B.scale i p z‖)
    ContinuousOn majorant (closure (B.domain i) ∩
      {z | (A.test i).workingAnchor - R.backstep ≤ z.re ∧
        B.far.threshold.Ready (A.test i).path z.re}) ∧
      ∀ z ∈ B.domain i, ‖weightedValue B i H D z‖ ≤ majorant z := by
  dsimp only
  have href : Continuous (fun z : ℂ => (A.test i).path.scale p z.re) :=
    Real.continuous_exp.comp
      (((A.test i).path.referenceLog_smooth p).continuous.comp Complex.continuous_re)
  have hscale := (B.scale_holomorphic i p le_rfl).continuousOn.norm
  refine ⟨(B.value_continuous i).norm.mul
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul href.continuousOn).add
        (continuousOn_const.mul (hscale.mono inter_subset_left)))), ?_⟩
  intro z hz
  rw [norm_weightedValue]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hbarrier := mul_le_mul_of_nonneg_left (B.barrier_bound i z (subset_closure hz)) hH
  change H * B.x i z ≤ H * (B.comparison * (A.test i).path.scale p z.re) at hbarrier
  have hscaleLower : -(B.scale i p z).re ≤ ‖B.scale i p z‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  nlinarith [mul_le_mul_of_nonneg_left hscaleLower hD]

/-- Preliminary real decay gives a finite bound on the actual cut's
real locus for each fixed member and weight. Its constants and starts
are allowed to depend on that member and the chosen order. -/
theorem exists_weightedValue_real_locus_bound (B : CoupledProxyFamily G)
    (i : ι) (left H D : ℝ) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hwin : (A.test i).workingAnchor - R.backstep ≤ left)
    (hready : ∀ u, left ≤ u → B.far.threshold.Ready (A.test i).path u)
    (preliminary : ∀ N : ℝ, 0 < N → ∃ M start : ℝ, 0 < M ∧ ∀ u : ℝ,
      start ≤ u → (u : ℂ) ∈ B.domain i →
      ‖B.value i u‖ ≤ M * Real.exp (-N * (A.test i).path.scale p u))
    (hscale : ∀ z ∈ B.domain i ∩ {w : ℂ | left < w.re}, 0 ≤ (B.scale i p z).re) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ z ∈ B.domain i ∩ {w : ℂ | left < w.re},
      z.im = 0 → ‖weightedValue B i H D z‖ ≤ bound := by
  let N := H * B.comparison + 1
  have hN : 0 < N := by dsimp [N]; nlinarith [B.comparison_positive]
  obtain ⟨M, start, hM, hpreliminary⟩ := preliminary N hN
  let majorant : ℂ → ℝ := fun z => ‖B.value i z‖ *
    Real.exp (H * B.comparison * (A.test i).path.scale p z.re + D * ‖B.scale i p z‖)
  obtain ⟨hcontinuous, hmajorant⟩ := weightedValue_le_continuous_majorant B i H D hH hD
  let compactPart : Set ℂ := Complex.ofReal '' Icc left start ∩ closure (B.domain i)
  have hcompact : IsCompact compactPart :=
    (isCompact_Icc.image Complex.continuous_ofReal).inter_right isClosed_closure
  obtain ⟨K, hK⟩ := hcompact.bddAbove_image (hcontinuous.mono fun w hw =>
    ⟨hw.2, by
      obtain ⟨x, hx, rfl⟩ := hw.1
      exact ⟨by simpa using hwin.trans hx.1, by simpa using hready x hx.1⟩⟩)
  refine ⟨max M K, hM.trans_le (le_max_left _ _), ?_⟩
  intro z hz him
  have heq : (z.re : ℂ) = z := by apply Complex.ext <;> simp [him]
  have hzreal : (z.re : ℂ) ∈ B.domain i := heq.symm ▸ hz.1
  by_cases hu : start ≤ z.re
  · have hvalue := hpreliminary z.re hu hzreal
    rw [heq] at hvalue
    have hbarrier := mul_le_mul_of_nonneg_left (B.barrier_bound i z (subset_closure hz.1)) hH
    change H * B.x i z ≤ H * (B.comparison * (A.test i).path.scale p z.re) at hbarrier
    have hexponent : H * B.x i z - D * (B.scale i p z).re ≤
        H * B.comparison * (A.test i).path.scale p z.re := by
      nlinarith [mul_nonneg hD (hscale z hz)]
    calc
      ‖weightedValue B i H D z‖ ≤
          (M * Real.exp (-N * (A.test i).path.scale p z.re)) *
            Real.exp (H * B.comparison * (A.test i).path.scale p z.re) := by
        rw [norm_weightedValue]
        exact mul_le_mul hvalue (Real.exp_le_exp.mpr hexponent) (Real.exp_nonneg _)
          (mul_nonneg hM.le (Real.exp_nonneg _))
      _ = M * Real.exp (-(A.test i).path.scale p z.re) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [N]
        ring
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_nonneg _))) hM.le
      _ ≤ max M K := by simpa only [mul_one] using le_max_left M K
  · have hmem : z ∈ compactPart := by
      refine ⟨?_, subset_closure hz.1⟩
      exact heq ▸ mem_image_of_mem Complex.ofReal ⟨hz.2.le, (lt_of_not_ge hu).le⟩
    exact (hmajorant z hz.1).trans ((hK (mem_image_of_mem majorant hmem)).trans (le_max_right _ _))

end Hilbert16.PackageProofs.WeightedMaximum
