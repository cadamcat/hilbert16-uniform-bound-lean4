import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.ExponentialBallJetBound
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.ExponentialPolarJetBound
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixLate
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # Logarithmic jets of late prefix functions -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Take C₀, ε₀, M, c from stablePrefixLate_ball. With W = exp s the ball radius
is ε₀/C₀^(m+1) * exp(-(c+m+1)*s). Shrink its fixed factor to ε ≤ 1.
The scale hypothesis gives norm ≤ exp s and absolute real part ≤ s.
Increase the norm-bound exponent from c to c+m+1 and apply
exists_expBall_logJetBound. Source: `07-regular.tex:459–509,528–557`. -/
theorem stablePrefixLate_logJetBound (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.stable S C) D) (Nw : ℕ) (j : Fin m) (α : Space j.val)
    (hl : (stableLeadNode A).val < j.val) (hσ : stableInverseIndex A < j.val) :
    ∃ Kl : ℝ, 0 ≤ Kl ∧ ∀ s : ℝ, 0 ≤ s →
      ∀ x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val,
        (∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| +
          logPlusNorm (flagScales (stableChartExtension A) x₀ l) ≤ s) →
        ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ Nw →
          logPlusNorm (complexIndependentJet wd
            (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α) x₀) ≤
            Kl * s + Kl := by
  obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hball⟩ :=
    stablePrefixLate_ball X C word A j α hl hσ
  have hCpos : 0 < C₀ := lt_of_lt_of_le one_pos hC₀
  have hinv0 : 0 ≤ (C₀ ^ (m + 1))⁻¹ := inv_nonneg.mpr (pow_nonneg hCpos.le _)
  have hinv1 : (C₀ ^ (m + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hC₀)
  have hεpos : 0 < min 1 ε₀ * (C₀ ^ (m + 1))⁻¹ :=
    mul_pos (lt_min one_pos hε₀) (inv_pos.mpr (pow_pos hCpos _))
  have hεle : min 1 ε₀ * (C₀ ^ (m + 1))⁻¹ ≤ 1 :=
    (mul_le_mul (min_le_left _ _) hinv1 hinv0 zero_le_one).trans_eq (one_mul 1)
  have hc' : 0 ≤ c + ((m + 1 : ℕ) : ℝ) := add_nonneg hc (Nat.cast_nonneg _)
  obtain ⟨Kl, hKl, hjet⟩ := exists_expBall_logJetBound (d := n + k) Nw
    (min 1 ε₀ * (C₀ ^ (m + 1))⁻¹) M (c + ((m + 1 : ℕ) : ℝ)) hεpos hεle hM hc'
  refine ⟨Kl, hKl, ?_⟩
  intro s hs x₀ hx₀ hscale wd hwd
  have hnorm : ∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ Real.exp s := by
    intro l hl'
    have h := hscale l hl'
    have habs := abs_nonneg (flagScales (stableChartExtension A) x₀ l).re
    calc ‖flagScales (stableChartExtension A) x₀ l‖
        ≤ max 1 ‖flagScales (stableChartExtension A) x₀ l‖ := le_max_right _ _
      _ = Real.exp (logPlusNorm (flagScales (stableChartExtension A) x₀ l)) := by
          rw [logPlusNorm, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
      _ ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith)
  have hre : ∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| ≤ s := by
    intro l hl'
    have h := hscale l hl'
    have hlog : 0 ≤ logPlusNorm (flagScales (stableChartExtension A) x₀ l) :=
      Real.log_nonneg (le_max_left _ _)
    linarith
  obtain ⟨ha, hb⟩ := hball (Real.exp s) s (Real.one_le_exp hs) hs x₀ hx₀ hnorm hre
  have hrad : ε₀ * Real.exp (-(c * s)) / (C₀ * Real.exp s) ^ (m + 1) =
      ε₀ * (C₀ ^ (m + 1))⁻¹ * Real.exp (-((c + ((m + 1 : ℕ) : ℝ)) * s)) := by
    rw [mul_pow, ← Real.exp_nat_mul,
      show -((c + ((m + 1 : ℕ) : ℝ)) * s) = -(c * s) + -(((m + 1 : ℕ) : ℝ) * s) by ring,
      Real.exp_add, Real.exp_neg (((m + 1 : ℕ) : ℝ) * s), div_eq_mul_inv]
    ring
  have hR : min 1 ε₀ * (C₀ ^ (m + 1))⁻¹ * Real.exp (-((c + ((m + 1 : ℕ) : ℝ)) * s)) ≤
      ε₀ * Real.exp (-(c * s)) / (C₀ * Real.exp s) ^ (m + 1) := by
    rw [hrad]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hinv0) (Real.exp_pos _).le
  have hcs : c * s ≤ (c + ((m + 1 : ℕ) : ℝ)) * s :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hs
  exact hjet s hs _ x₀ (ha.mono (Metric.ball_subset_ball hR))
    (fun x hx => (hb x (Metric.ball_subset_ball hR hx)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcs) hM)) wd hwd

end Hilbert16.OneRateLayers
