import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.ExponentialPolarJetBound
import Hilbert16.OneRateLayers.Pending.WeightedBidisk
/-! # Logarithmic jets of weighted prefix functions -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A bound on the logarithmic norm gives the exponential bound on the norm. -/
private lemma wprefix_norm_le_exp_of_logPlusNorm {z : ℂ} {s : ℝ}
    (h : logPlusNorm z ≤ s) : ‖z‖ ≤ Real.exp s := by
  unfold logPlusNorm at h
  have hpos : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp hpos).mp h)

/-- The logarithmic norm is nonnegative. -/
private lemma wprefix_logPlusNorm_nonneg (z : ℂ) : 0 ≤ logPlusNorm z := by
  unfold logPlusNorm
  exact Real.log_nonneg (le_max_left _ _)

/-- The exponentially shrunken radius lies below the bidisk radius at `exp s`
once the leading scale is at most `exp s`. -/
private lemma wprefix_radius_comparison {C₀ ε₀ ε L s c' : ℝ} {p : ℕ}
    (hC₀ : 1 ≤ C₀) (hε₀ : 0 < ε₀) (hεle : ε ≤ ε₀ / (2 * C₀ ^ (p + 1)))
    (hs : 0 ≤ s) (hL : 0 ≤ L) (hLe : L ≤ Real.exp s) (hc' : (p : ℝ) + 2 ≤ c') :
    ε * Real.exp (-(c' * s)) ≤ ε₀ / ((C₀ * Real.exp s) ^ (p + 1) * (1 + L)) := by
  have hC0 : 0 < C₀ := lt_of_lt_of_le one_pos hC₀
  have hE1 : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hE0 : 0 < Real.exp s := Real.exp_pos s
  have hCE : 0 < C₀ * Real.exp s := mul_pos hC0 hE0
  have hD1 : 0 < (C₀ * Real.exp s) ^ (p + 1) * (1 + L) :=
    mul_pos (pow_pos hCE _) (by linarith)
  have hden : 0 < 2 * C₀ ^ (p + 1) := mul_pos two_pos (pow_pos hC0 _)
  -- exp(-c' s) ≤ exp(-(p+2) s), and exp(-(p+2) s) * exp(s)^(p+2) = 1
  have h1 : Real.exp (-(c' * s)) ≤ Real.exp (-(((p : ℝ) + 2) * s)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc' hs))
  have hEpow : Real.exp s ^ (p + 2) = Real.exp (((p : ℝ) + 2) * s) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hG : Real.exp (-(((p : ℝ) + 2) * s)) * Real.exp s ^ (p + 2) = 1 := by
    rw [hEpow, ← Real.exp_add]
    simp
  have hG0 : 0 ≤ Real.exp (-(((p : ℝ) + 2) * s)) := (Real.exp_pos _).le
  have hQ0 : 0 ≤ ε₀ / (2 * C₀ ^ (p + 1)) := div_nonneg hε₀.le hden.le
  have hQmul : ε₀ / (2 * C₀ ^ (p + 1)) * (2 * C₀ ^ (p + 1)) = ε₀ :=
    div_mul_cancel₀ ε₀ hden.ne'
  have hL' : 1 + L ≤ 2 * Real.exp s := by linarith
  have hD2 : (C₀ * Real.exp s) ^ (p + 1) * (1 + L) ≤
      2 * C₀ ^ (p + 1) * Real.exp s ^ (p + 2) := by
    calc (C₀ * Real.exp s) ^ (p + 1) * (1 + L)
        ≤ (C₀ * Real.exp s) ^ (p + 1) * (2 * Real.exp s) :=
          mul_le_mul_of_nonneg_left hL' (pow_pos hCE _).le
      _ = 2 * C₀ ^ (p + 1) * Real.exp s ^ (p + 2) := by ring
  have hkey : ε₀ / (2 * C₀ ^ (p + 1)) * Real.exp (-(((p : ℝ) + 2) * s)) *
      ((C₀ * Real.exp s) ^ (p + 1) * (1 + L)) ≤ ε₀ := by
    calc ε₀ / (2 * C₀ ^ (p + 1)) * Real.exp (-(((p : ℝ) + 2) * s)) *
          ((C₀ * Real.exp s) ^ (p + 1) * (1 + L))
        ≤ ε₀ / (2 * C₀ ^ (p + 1)) * Real.exp (-(((p : ℝ) + 2) * s)) *
          (2 * C₀ ^ (p + 1) * Real.exp s ^ (p + 2)) :=
          mul_le_mul_of_nonneg_left hD2 (mul_nonneg hQ0 hG0)
      _ = (ε₀ / (2 * C₀ ^ (p + 1)) * (2 * C₀ ^ (p + 1))) *
          (Real.exp (-(((p : ℝ) + 2) * s)) * Real.exp s ^ (p + 2)) := by ring
      _ = ε₀ := by rw [hQmul, hG, mul_one]
  calc ε * Real.exp (-(c' * s))
      ≤ ε₀ / (2 * C₀ ^ (p + 1)) * Real.exp (-(((p : ℝ) + 2) * s)) :=
        mul_le_mul hεle h1 (Real.exp_pos _).le hQ0
    _ ≤ ε₀ / ((C₀ * Real.exp s) ^ (p + 1) * (1 + L)) :=
        (le_div_iff₀ hD1).mpr hkey

/-- Apply layerPrefixWeighted_bidisk at W = exp s. Every supplied logarithmic
bound gives a norm bound exp s. Its radius is at least
ε₀/(2*C₀^(m+1)) * exp(-(m+2)*s), since 1+norm(leading scale) ≤ 2 exp s.
Shrink ε to min 1 of that fixed factor and raise the exponent to max c (m+2),
then apply exists_expPolarBall_logJetBound. All constants precede s.
Source: `07-regular.tex:459–526,528–557`. -/
theorem layerPrefixWeighted_logJetBound (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.layer S C) D) (Nw : ℕ) (j : Fin m) (α : Space j.val)
    (hl : (layerLeadNode A).val < j.val) (hσ : j.val ≤ layerInverseIndex A)
    {η : ℝ} (hη : 0 < η) :
    ∃ Kw : ℝ, 0 ≤ Kw ∧ ∀ s : ℝ, 0 ≤ s →
      ∀ x₀ ∈ layerPrefixDomain X C word (layerChartData A) j.val,
        (∀ l, j ≤ l → |(flagScales (layerChartExtension A) x₀ l).re| +
          logPlusNorm (flagScales (layerChartExtension A) x₀ l) ≤ s) →
        η ≤ ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ →
        logPlusNorm (flagScales (layerChartExtension A) x₀ (layerLeadNode A)) ≤ s →
        (∀ t, ¬ (layerPresentation X C word (layerChartData A) 0 0).Early j.val t →
          logPlusNorm (((layerPresentation X C word (layerChartData A) 0 0).pointAt j.val x₀).1 t) ≤ s) →
        ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ Nw →
          logPlusNorm (complexIndependentJet wd
            (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α) x₀) ≤
            Kw * s + Kw := by
  -- constants of the weighted bidisk bound, independent of s
  obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hbd⟩ :=
    layerPrefixWeighted_bidisk X C word A j α hl hσ hη
  have hC0 : 0 < C₀ := lt_of_lt_of_le one_pos hC₀
  have hden : 0 < 2 * C₀ ^ (m + 1) := mul_pos two_pos (pow_pos hC0 _)
  -- the shrunken radius and the enlarged exponent
  obtain ⟨ε, hεpos, hε₁, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ ε₀ / (2 * C₀ ^ (m + 1)) :=
    ⟨min 1 (ε₀ / (2 * C₀ ^ (m + 1))),
      lt_min one_pos (div_pos hε₀ hden), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨c', hcc', hc'm⟩ : ∃ c' : ℝ, c ≤ c' ∧ (m : ℝ) + 2 ≤ c' :=
    ⟨max c ((m : ℝ) + 2), le_max_left _ _, le_max_right _ _⟩
  have hc'0 : 0 ≤ c' := le_trans hc hcc'
  obtain ⟨Kexp, hKexp0, hKexp⟩ :=
    exists_expPolarBall_logJetBound (d := n + k) Nw ε M c' hεpos hε₁ hM hc'0
  refine ⟨Kexp, hKexp0, ?_⟩
  intro s hs x₀ hx₀ h1 h2 h3 h4 wd hwd
  have hE1 : 1 ≤ Real.exp s := Real.one_le_exp hs
  -- logarithmic bounds give the exponential bounds at W = exp s
  have hscale : ∀ l : Fin m, j ≤ l →
      ‖flagScales (layerChartExtension A) x₀ l‖ ≤ Real.exp s := by
    intro l hjl
    apply wprefix_norm_le_exp_of_logPlusNorm
    linarith [h1 l hjl, abs_nonneg ((flagScales (layerChartExtension A) x₀ l).re),
      wprefix_logPlusNorm_nonneg (flagScales (layerChartExtension A) x₀ l)]
  have hre : ∀ l : Fin m, j ≤ l →
      |(flagScales (layerChartExtension A) x₀ l).re| ≤ s := by
    intro l hjl
    linarith [h1 l hjl, wprefix_logPlusNorm_nonneg (flagScales (layerChartExtension A) x₀ l)]
  have htail : ∀ t, ¬ (layerPresentation X C word (layerChartData A) 0 0).Early j.val t →
      ‖((layerPresentation X C word (layerChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤
        Real.exp s :=
    fun t ht => wprefix_norm_le_exp_of_logPlusNorm (h4 t ht)
  obtain ⟨hA, hEq, hBd⟩ := hbd (Real.exp s) s hE1 hs x₀ hx₀ hscale hre h2 htail
  have hLe : ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ ≤ Real.exp s :=
    wprefix_norm_le_exp_of_logPlusNorm h3
  have hr := wprefix_radius_comparison hC₀ hε₀ hεle hs (norm_nonneg _) hLe hc'm
  -- transfer the bidisk data to the smaller radius of the logarithmic ball
  have hA' : AnalyticOnNhd ℂ (layerPolarizedPrefix X C word A j.val j.isLt.le α)
      (Metric.ball (x₀, star x₀) (ε * Real.exp (-(c' * s)))) :=
    hA.mono (Metric.ball_subset_ball hr)
  have hEq' : ∀ x ∈ Metric.ball x₀ (ε * Real.exp (-(c' * s))),
      layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α x =
        layerPolarizedPrefix X C word A j.val j.isLt.le α (x, star x) :=
    fun x hx => hEq x (Metric.ball_subset_ball hr hx)
  have hBd' : ∀ p ∈ Metric.ball (x₀, star x₀) (ε * Real.exp (-(c' * s))),
      ‖layerPolarizedPrefix X C word A j.val j.isLt.le α p‖ ≤ M * Real.exp (c' * s) := by
    intro p hp
    have hexp : Real.exp (c * s) ≤ Real.exp (c' * s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcc' hs)
    exact (hBd p (Metric.ball_subset_ball hr hp)).trans
      (mul_le_mul_of_nonneg_left hexp hM)
  exact hKexp s hs (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α)
    (layerPolarizedPrefix X C word A j.val j.isLt.le α) x₀ hA' hEq' hBd' wd hwd

end Hilbert16.OneRateLayers
