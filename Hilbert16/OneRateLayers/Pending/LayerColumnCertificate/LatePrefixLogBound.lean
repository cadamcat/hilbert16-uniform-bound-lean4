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
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.LayerPrefixLate
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.ExponentialBallJetBound
/-! # Logarithmic jets of late prefix functions -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Cauchy estimates on the ball of radius `ε exp (-c s)`: a holomorphic function
bounded by `M exp (c s)` there has logarithmic jets of order at most `N` at the
centre, bounded by an affine function of `s`. The constant is explicit:
`log (max 1 (M ((N+1)/ε)^N)) + c (N+1)`. Source: `04-calculus.tex:90–158,245–313`. -/
private theorem expBall_logJetBound_aux {d : ℕ} (N : ℕ) (ε M c : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hM : 0 ≤ M) (hc : 0 ≤ c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 ≤ s →
      ∀ (f : ComplexSpace d → ℂ) (x₀ : ComplexSpace d),
        AnalyticOnNhd ℂ f (Metric.ball x₀ (ε * Real.exp (-(c * s)))) →
        (∀ x ∈ Metric.ball x₀ (ε * Real.exp (-(c * s))), ‖f x‖ ≤ M * Real.exp (c * s)) →
        ∀ w : List (ComplexDerivativeSlot d), w.length ≤ N →
          logPlusNorm (complexIndependentJet w f x₀) ≤ K * s + K := by
  set G : ℝ := max 1 (M * ((N + 1) / ε) ^ N)
  have hG1 : 1 ≤ G := le_max_left _ _
  have hG0 : 0 < G := by linarith
  have hlogG : 0 ≤ Real.log G := Real.log_nonneg hG1
  have hcN : 0 ≤ c * ((N : ℝ) + 1) := mul_nonneg hc (by positivity)
  refine ⟨Real.log G + c * ((N : ℝ) + 1), add_nonneg hlogG hcN, ?_⟩
  intro s hs f x₀ hana hbnd w hw
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hN1ne : (N : ℝ) + 1 ≠ 0 := by positivity
  have hexp1 : Real.exp (-(c * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hs))
  have hE0 : 0 < Real.exp (c * s) := Real.exp_pos _
  set rad : ℝ := ε * Real.exp (-(c * s)) with hrad
  have hrad0 : 0 < rad := mul_pos hε (Real.exp_pos _)
  have hradε : rad ≤ ε := by rw [hrad]; exact mul_le_of_le_one_right hε.le hexp1
  set δ : ℝ := rad / ((N : ℝ) + 1) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos hrad0 (by linarith)
  have hδ1 : δ ≤ 1 := by
    rw [hδ]; exact (div_le_self hrad0.le hN1).trans (hradε.trans hε₁)
  have hradδ : rad = δ * ((N : ℝ) + 1) := by rw [hδ]; field_simp
  have hlen : (w.length : ℝ) ≤ N := by exact_mod_cast hw
  have hyball : x₀ ∈ Metric.ball x₀ (rad - (w.length : ℝ) * δ) := by
    apply Metric.mem_ball_self
    nlinarith [mul_nonneg hδ0.le (sub_nonneg.mpr hlen)]
  have hcIJ := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball hana hbnd w hδ0 hyball
  have hpow : δ ^ N ≤ δ ^ w.length := pow_le_pow_of_le_one hδ0.le hδ1 hw
  have hnum : 0 ≤ M * Real.exp (c * s) := mul_nonneg hM hE0.le
  have hkey : M * Real.exp (c * s) / δ ^ N =
      M * ((N + 1) / ε) ^ N * Real.exp (c * ((N : ℝ) + 1) * s) := by
    have h1 : Real.exp (c * ((N : ℝ) + 1) * s) = Real.exp (c * s) ^ (N + 1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h2 : δ = ε / (((N : ℝ) + 1) * Real.exp (c * s)) := by
      rw [hδ, hrad, Real.exp_neg]
      field_simp
    rw [h1, h2, div_pow ε (((N : ℝ) + 1) * Real.exp (c * s)) N, div_div_eq_mul_div,
      div_pow ((N : ℝ) + 1) ε N, mul_pow ((N : ℝ) + 1) (Real.exp (c * s)) N]
    ring
  have hnorm : ‖complexIndependentJet w f x₀‖ ≤
      M * ((N + 1) / ε) ^ N * Real.exp (c * ((N : ℝ) + 1) * s) := by
    rw [← hkey]
    exact hcIJ.trans (div_le_div_of_nonneg_left hnum (pow_pos hδ0 N) hpow)
  have hGle : M * ((N + 1) / ε) ^ N ≤ G := le_max_right _ _
  have hB0 : 0 ≤ c * ((N : ℝ) + 1) * s := mul_nonneg hcN hs
  have hB1 : 1 ≤ Real.exp (c * ((N : ℝ) + 1) * s) := Real.one_le_exp hB0
  have hGB1 : 1 ≤ G * Real.exp (c * ((N : ℝ) + 1) * s) := by nlinarith
  have hmax : max 1 ‖complexIndependentJet w f x₀‖ ≤ G * Real.exp (c * ((N : ℝ) + 1) * s) :=
    max_le hGB1 (hnorm.trans (mul_le_mul_of_nonneg_right hGle (Real.exp_pos _).le))
  have hlog : logPlusNorm (complexIndependentJet w f x₀) ≤
      Real.log G + c * ((N : ℝ) + 1) * s := by
    unfold logPlusNorm
    calc Real.log (max 1 ‖complexIndependentJet w f x₀‖)
        ≤ Real.log (G * Real.exp (c * ((N : ℝ) + 1) * s)) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
      _ = Real.log G + c * ((N : ℝ) + 1) * s := by
          rw [Real.log_mul hG0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hsplit : (Real.log G + c * ((N : ℝ) + 1)) * s + (Real.log G + c * ((N : ℝ) + 1)) =
      (Real.log G + c * ((N : ℝ) + 1) * s) +
        (Real.log G * s + c * ((N : ℝ) + 1)) := by
    ring
  have hlogs : 0 ≤ Real.log G * s := mul_nonneg hlogG hs
  linarith

/-- Take C₀, ε₀, M, c from layerPrefixLate_ball. With W = exp s the ball radius
is ε₀/C₀^(m+1) * exp(-(c+m+1)*s). Shrink its fixed factor to ε ≤ 1.
The scale hypothesis gives norm ≤ exp s and absolute real part ≤ s.
Increase the norm-bound exponent from c to c+m+1 and apply
exists_expBall_logJetBound. Source: `07-regular.tex:459–509,528–557`. -/
theorem layerPrefixLate_logJetBound (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.layer S C) D) (Nw : ℕ) (j : Fin m) (α : Space j.val)
    (hl : (layerLeadNode A).val < j.val) (hσ : layerInverseIndex A < j.val) :
    ∃ Kl : ℝ, 0 ≤ Kl ∧ ∀ s : ℝ, 0 ≤ s →
      ∀ x₀ ∈ layerPrefixDomain X C word (layerChartData A) j.val,
        (∀ l, j ≤ l → |(flagScales (layerChartExtension A) x₀ l).re| +
          logPlusNorm (flagScales (layerChartExtension A) x₀ l) ≤ s) →
        ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ Nw →
          logPlusNorm (complexIndependentJet wd
            (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α) x₀) ≤
            Kl * s + Kl := by
  obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hball⟩ :=
    layerPrefixLate_ball X C word A j α hl hσ
  have hC₀0 : 0 < C₀ := lt_of_lt_of_le one_pos hC₀
  have hq : 0 < ε₀ / C₀ ^ (m + 1) := div_pos hε₀ (pow_pos hC₀0 _)
  obtain ⟨Kc, hKc0, hKc⟩ := expBall_logJetBound_aux (d := n + k) Nw
    (min 1 (ε₀ / C₀ ^ (m + 1))) M (c + ((m : ℝ) + 1)) (lt_min one_pos hq) (min_le_left _ _) hM
    (add_nonneg hc (by positivity))
  refine ⟨Kc, hKc0, ?_⟩
  intro s hs x₀ hx₀ hsc wd hwd
  -- the scale hypotheses give ‖z_l‖ ≤ exp s and |Re z_l| ≤ s
  have hW : ∀ l : Fin m, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ Real.exp s ∧
      |(flagScales (layerChartExtension A) x₀ l).re| ≤ s := by
    intro l hl'
    have h := hsc l hl'
    have hnn : 0 ≤ logPlusNorm (flagScales (layerChartExtension A) x₀ l) := by
      unfold logPlusNorm
      exact Real.log_nonneg (le_max_left _ _)
    have hre : |(flagScales (layerChartExtension A) x₀ l).re| ≤ s := by linarith
    have hlpn : logPlusNorm (flagScales (layerChartExtension A) x₀ l) ≤ s := by
      linarith [abs_nonneg (flagScales (layerChartExtension A) x₀ l).re]
    have hpos : 0 < max 1 ‖flagScales (layerChartExtension A) x₀ l‖ :=
      lt_of_lt_of_le one_pos (le_max_left _ _)
    unfold logPlusNorm at hlpn
    exact ⟨(le_max_right _ _).trans ((Real.log_le_iff_le_exp hpos).mp hlpn), hre⟩
  obtain ⟨hana, hbd⟩ := hball (Real.exp s) s (Real.one_le_exp hs) hs x₀ hx₀
    (fun l hl' => (hW l hl').1) (fun l hl' => (hW l hl').2)
  -- the shrunken radius lies inside the radius of the Cauchy estimate
  have hsub : min 1 (ε₀ / C₀ ^ (m + 1)) * Real.exp (-((c + ((m : ℝ) + 1)) * s)) ≤
      ε₀ * Real.exp (-(c * s)) / (C₀ * Real.exp s) ^ (m + 1) := by
    have h1 : Real.exp (-((c + ((m : ℝ) + 1)) * s)) =
        Real.exp (-(c * s)) / Real.exp s ^ (m + 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1
      push_cast
      ring
    have h2 : ε₀ * Real.exp (-(c * s)) / (C₀ * Real.exp s) ^ (m + 1) =
        ε₀ / C₀ ^ (m + 1) * Real.exp (-((c + ((m : ℝ) + 1)) * s)) := by
      rw [h1, mul_pow]
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
  refine hKc s hs (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α) x₀
    (hana.mono (Metric.ball_subset_ball hsub)) ?_ wd hwd
  intro x hx
  refine (hbd x (Metric.ball_subset_ball hsub hx)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hs

end Hilbert16.OneRateLayers
