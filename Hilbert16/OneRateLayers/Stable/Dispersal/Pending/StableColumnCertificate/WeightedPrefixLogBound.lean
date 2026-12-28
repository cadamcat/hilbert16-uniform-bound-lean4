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
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.ExponentialPolarJetBound
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # Logarithmic jets of weighted prefix functions -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Apply stablePrefixWeighted_bidisk at W = exp s. Every supplied logarithmic
bound gives a norm bound exp s. Its radius is at least
ε₀/(2*C₀^(m+1)) * exp(-(m+2)*s), since 1+norm(leading scale) ≤ 2 exp s.
Shrink ε to min 1 of that fixed factor and raise the exponent to max c (m+2),
then apply exists_expPolarBall_logJetBound. All constants precede s.
Source: `07-regular.tex:459–526,528–557`. -/
theorem stablePrefixWeighted_logJetBound (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.stable S C) D) (Nw : ℕ) (j : Fin m) (α : Space j.val)
    (hl : (stableLeadNode A).val < j.val) (hσ : j.val ≤ stableInverseIndex A)
    {η : ℝ} (hη : 0 < η) :
    ∃ Kw : ℝ, 0 ≤ Kw ∧ ∀ s : ℝ, 0 ≤ s →
      ∀ x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val,
        (∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| +
          logPlusNorm (flagScales (stableChartExtension A) x₀ l) ≤ s) →
        η ≤ ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ →
        logPlusNorm (flagScales (stableChartExtension A) x₀ (stableLeadNode A)) ≤ s →
        (∀ t, ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j.val t →
          logPlusNorm (((stablePresentation X C word (stableChartData A) 0 0).pointAt j.val x₀).1 t) ≤ s) →
        ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ Nw →
          logPlusNorm (complexIndependentJet wd
            (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α) x₀) ≤
            Kw * s + Kw := by
  have hnorm : ∀ z : ℂ, ‖z‖ ≤ Real.exp (logPlusNorm z) := by
    intro z
    rw [logPlusNorm, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _
  have hlpn : ∀ z : ℂ, 0 ≤ logPlusNorm z := by
    intro z
    rw [logPlusNorm]
    exact Real.log_nonneg (le_max_left _ _)
  obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hbd⟩ :=
    stablePrefixWeighted_bidisk X C word A j α hl hσ hη
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le one_pos hC₀
  have hC₀pow : 0 < 2 * C₀ ^ (m + 1) := mul_pos two_pos (pow_pos hC₀pos _)
  have hεpos : 0 < min 1 (ε₀ / (2 * C₀ ^ (m + 1))) :=
    lt_min one_pos (div_pos hε₀ hC₀pow)
  have hc' : 0 ≤ max c ((m : ℝ) + 2) := le_trans hc (le_max_left _ _)
  obtain ⟨Kw, hKw0, hKw⟩ := exists_expPolarBall_logJetBound (d := n + k) Nw
    (min 1 (ε₀ / (2 * C₀ ^ (m + 1)))) M (max c ((m : ℝ) + 2))
    hεpos (min_le_left _ _) hM hc'
  refine ⟨Kw, hKw0, ?_⟩
  intro s hs x₀ hx₀ hl1 hηl hlead hpt wd hwd
  have hexp1 : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hW1 : ∀ l : Fin m, j ≤ l →
      ‖flagScales (stableChartExtension A) x₀ l‖ ≤ Real.exp s := by
    intro l hl'
    have h := hl1 l hl'
    have h0 := hlpn (flagScales (stableChartExtension A) x₀ l)
    have h1 := abs_nonneg (flagScales (stableChartExtension A) x₀ l).re
    exact (hnorm (flagScales (stableChartExtension A) x₀ l)).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hW2 : ∀ l : Fin m, j ≤ l →
      |(flagScales (stableChartExtension A) x₀ l).re| ≤ s := by
    intro l hl'
    have h := hl1 l hl'
    have h0 := hlpn (flagScales (stableChartExtension A) x₀ l)
    linarith
  have hW3 : ∀ t, ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j.val t →
      ‖((stablePresentation X C word (stableChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤
        Real.exp s := by
    intro t ht
    exact (hnorm _).trans (Real.exp_le_exp.mpr (hpt t ht))
  obtain ⟨hA, hEq, hB⟩ := hbd (Real.exp s) s hexp1 hs x₀ hx₀ hW1 hW2 hηl hW3
  have hlead1 : 1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ ≤
      2 * Real.exp s := by
    have h1 : ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ ≤ Real.exp s :=
      (hnorm _).trans (Real.exp_le_exp.mpr hlead)
    linarith
  have hpow : Real.exp s ^ (m + 1) * Real.exp s = Real.exp (((m : ℝ) + 2) * s) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hPpos : 0 < (C₀ * Real.exp s) ^ (m + 1) *
      (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖) := by
    have h1 : 0 ≤ ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ :=
      norm_nonneg _
    exact mul_pos (pow_pos (mul_pos hC₀pos (Real.exp_pos s)) _) (by linarith)
  have hPQ : (C₀ * Real.exp s) ^ (m + 1) *
      (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖) ≤
      2 * C₀ ^ (m + 1) * Real.exp (((m : ℝ) + 2) * s) := by
    rw [mul_pow, ← hpow]
    have hnn : 0 ≤ C₀ ^ (m + 1) * Real.exp s ^ (m + 1) :=
      (mul_pos (pow_pos hC₀pos _) (pow_pos (Real.exp_pos s) _)).le
    calc C₀ ^ (m + 1) * Real.exp s ^ (m + 1) *
          (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖)
        ≤ C₀ ^ (m + 1) * Real.exp s ^ (m + 1) * (2 * Real.exp s) :=
          mul_le_mul_of_nonneg_left hlead1 hnn
      _ = 2 * C₀ ^ (m + 1) * (Real.exp s ^ (m + 1) * Real.exp s) := by ring
  have hrR : min 1 (ε₀ / (2 * C₀ ^ (m + 1))) * Real.exp (-(max c ((m : ℝ) + 2) * s)) ≤
      ε₀ / ((C₀ * Real.exp s) ^ (m + 1) *
        (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖)) := by
    have hexple : Real.exp (-(max c ((m : ℝ) + 2) * s)) ≤
        Real.exp (-(((m : ℝ) + 2) * s)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right _ _) hs))
    calc min 1 (ε₀ / (2 * C₀ ^ (m + 1))) * Real.exp (-(max c ((m : ℝ) + 2) * s))
        ≤ ε₀ / (2 * C₀ ^ (m + 1)) * Real.exp (-(((m : ℝ) + 2) * s)) :=
          mul_le_mul (min_le_right _ _) hexple (Real.exp_nonneg _)
            (div_nonneg hε₀.le hC₀pow.le)
      _ = ε₀ / (2 * C₀ ^ (m + 1) * Real.exp (((m : ℝ) + 2) * s)) := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_div]
      _ ≤ ε₀ / ((C₀ * Real.exp s) ^ (m + 1) *
          (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖)) :=
          div_le_div_of_nonneg_left hε₀.le hPpos hPQ
  have hGb : ∀ p ∈ Metric.ball (x₀, star x₀)
      (min 1 (ε₀ / (2 * C₀ ^ (m + 1))) * Real.exp (-(max c ((m : ℝ) + 2) * s))),
      ‖stablePolarizedPrefix X C word A j.val j.isLt.le α p‖ ≤
        M * Real.exp (max c ((m : ℝ) + 2) * s) := by
    intro p hp
    have hp' := hB p (Metric.ball_subset_ball hrR hp)
    refine hp'.trans (mul_le_mul_of_nonneg_left ?_ hM)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
  exact hKw s hs (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)
    (stablePolarizedPrefix X C word A j.val j.isLt.le α) x₀
    (hA.mono (Metric.ball_subset_ball hrR))
    (fun x hx => hEq x (Metric.ball_subset_ball hrR hx))
    hGb wd hwd

end Hilbert16.OneRateLayers
