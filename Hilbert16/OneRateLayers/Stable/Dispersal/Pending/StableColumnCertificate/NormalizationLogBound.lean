import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.ExponentialBallJetBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LatePointMotion
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # Logarithmic bounds for normalization jets -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Use stableLatePoint_motion with W=exp(s), epsilon=1: on its ball the retained
scales move by at most 1. Put q=m+1, d=sum(abs r.exponent), c=q+d,
epsilon=C0^(-q), M=exp(d). The smaller radius epsilon*exp(-c*s) lies in that
ball. Earlier exponents vanish by r.no_earlier, so the real exponent is at
most d*(s+1), giving norm at most M*exp(c*s). Holomorphy follows from
analyticOnNhd_flagScales on the base extension. Apply exists_expBall_logJetBound.
Source: `04-calculus.tex:95–109,245–313,315–354`. -/
theorem stableNormalization_logJetBound (A : PrimitiveFlagMap (.stable S C) D)
    (r : NormalizationRequest m) (Nw : ℕ) :
    ∃ Kn : ℝ, 0 ≤ Kn ∧ ∀ (s : ℝ), 0 ≤ s → ∀ x₀ : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (stableChartRadius A) →
      (∀ l, r.band ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| +
        logPlusNorm (flagScales (stableChartExtension A) x₀ l) ≤ s) →
      ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ Nw →
        logPlusNorm (complexIndependentJet wd
          (fun x => Complex.exp (∑ l, (r.exponent l : ℂ) *
            flagScales (stableChartExtension A) x l)) x₀) ≤ Kn * s + Kn := by
  obtain ⟨C₀, hC₀, hmot⟩ := stableLatePoint_motion A
  -- The chart extension and the base extension share their background, so the scales agree.
  have hfs : ∀ (x : ComplexSpace (n + k)) (l : Fin m),
      flagScales (stableChartExtension A) x l = flagScales (stableBaseExtension D) x l :=
    fun _ _ => rfl
  simp only [hfs]
  -- d = sum of the absolute exponents, c = (m + 1) + d, M = exp d.
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ∑ l, |r.exponent l| := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact Finset.sum_nonneg fun l _ => abs_nonneg _
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((m + 1 : ℕ) : ℝ) + d := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact add_nonneg (Nat.cast_nonneg _) hd0
  have hCpos : 0 < C₀ := lt_of_lt_of_le one_pos hC₀
  have hεpos : 0 < (C₀ ^ (m + 1))⁻¹ := inv_pos.mpr (pow_pos hCpos _)
  have hεle : (C₀ ^ (m + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hC₀)
  obtain ⟨Kn, hKn, hjet⟩ := exists_expBall_logJetBound (d := n + k) Nw
    ((C₀ ^ (m + 1))⁻¹) (Real.exp d) c hεpos hεle (Real.exp_pos d).le hc0
  refine ⟨Kn, hKn, ?_⟩
  intro s hs x₀ hx₀ hband wd hwd
  have hW : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hcs : d * s ≤ c * s :=
    mul_le_mul_of_nonneg_right (by rw [hc]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)) hs
  -- At the centre, every scale from the band on has norm at most exp s.
  have hnorm : ∀ l, r.band ≤ l → ‖flagScales (stableBaseExtension D) x₀ l‖ ≤ Real.exp s := by
    intro l hl
    have hlog : logPlusNorm (flagScales (stableBaseExtension D) x₀ l) ≤ s := by
      have h1 := hband l hl
      have h2 : 0 ≤ |(flagScales (stableBaseExtension D) x₀ l).re| := abs_nonneg _
      linarith
    calc ‖flagScales (stableBaseExtension D) x₀ l‖
        ≤ max 1 ‖flagScales (stableBaseExtension D) x₀ l‖ := le_max_right _ _
      _ = Real.exp (logPlusNorm (flagScales (stableBaseExtension D) x₀ l)) := by
          rw [logPlusNorm, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
      _ ≤ Real.exp s := Real.exp_le_exp.mpr hlog
  -- The radius (C₀^(m+1))⁻¹ exp(-c s) lies inside the ball of the motion lemma with tolerance 1.
  have hrad : (C₀ ^ (m + 1))⁻¹ * Real.exp (-(c * s)) ≤ 1 / (C₀ * Real.exp s) ^ (m + 1) := by
    have h1 : Real.exp (-(c * s)) ≤ Real.exp (-(((m + 1 : ℕ) : ℝ) * s)) := by
      apply Real.exp_le_exp.mpr
      have hq : ((m + 1 : ℕ) : ℝ) ≤ c := by
        rw [hc]
        exact le_add_of_nonneg_right hd0
      linarith [mul_le_mul_of_nonneg_right hq hs]
    have h2 : 1 / (C₀ * Real.exp s) ^ (m + 1)
        = (C₀ ^ (m + 1))⁻¹ * Real.exp (-(((m + 1 : ℕ) : ℝ) * s)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, mul_pow, one_div, mul_inv]
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 hεpos.le
  -- On the radius ball, the ordinary part stays in the chart domain and the scales from the band on move by at most 1.
  have hmotion : ∀ x ∈ Metric.ball x₀ ((C₀ ^ (m + 1))⁻¹ * Real.exp (-(c * s))),
      complexOrdinaryPart x ∈ (stableBaseChartData A).ordinaryDomain ∧
      ∀ l, r.band ≤ l →
        ‖flagScales (stableBaseExtension D) x l - flagScales (stableBaseExtension D) x₀ l‖ ≤ 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hxd : ‖x - x₀‖ < 1 / (C₀ * Real.exp s) ^ (m + 1) := lt_of_lt_of_le hx hrad
    obtain ⟨h1, -, -, -, -, h6, -⟩ :=
      hmot r.band (Real.exp s) 1 hW one_pos le_rfl x₀ x hx₀ hnorm hxd
    exact ⟨h1, h6⟩
  have hdom : ∀ x ∈ Metric.ball x₀ ((C₀ ^ (m + 1))⁻¹ * Real.exp (-(c * s))),
      complexOrdinaryPart x ∈ (stableBaseExtension D).domain :=
    fun x hx => (hmotion x hx).1.1.1
  -- Holomorphy of the exponential of the weighted scales on the radius ball.
  have hana : AnalyticOnNhd ℂ
      (fun x => Complex.exp (∑ l, (r.exponent l : ℂ) * flagScales (stableBaseExtension D) x l))
      (Metric.ball x₀ ((C₀ ^ (m + 1))⁻¹ * Real.exp (-(c * s)))) := by
    refine AnalyticOnNhd.cexp ?_
    refine Finset.analyticOnNhd_fun_sum Finset.univ (fun l _ => analyticOnNhd_const.mul ?_)
    exact (analyticOnNhd_flagScales (stableBaseExtension D) l).mono (fun x hx => hdom x hx)
  -- Norm bound: the real exponent is at most d (s + 1) because earlier exponents vanish.
  have hbound : ∀ x ∈ Metric.ball x₀ ((C₀ ^ (m + 1))⁻¹ * Real.exp (-(c * s))),
      ‖Complex.exp (∑ l, (r.exponent l : ℂ) * flagScales (stableBaseExtension D) x l)‖
        ≤ Real.exp d * Real.exp (c * s) := by
    intro x hx
    have hscale := (hmotion x hx).2
    have hterm : ∀ l, ((r.exponent l : ℂ) * flagScales (stableBaseExtension D) x l).re
        ≤ |r.exponent l| * (s + 1) := by
      intro l
      rw [Complex.re_ofReal_mul]
      by_cases hl : r.band ≤ l
      · have hlog0 : 0 ≤ logPlusNorm (flagScales (stableBaseExtension D) x₀ l) :=
          Real.log_nonneg (le_max_left _ _)
        have hre0 : |(flagScales (stableBaseExtension D) x₀ l).re| ≤ s := by
          linarith [hband l hl]
        have hdiff : |(flagScales (stableBaseExtension D) x l).re
            - (flagScales (stableBaseExtension D) x₀ l).re| ≤ 1 := by
          rw [← Complex.sub_re]
          exact (Complex.abs_re_le_norm _).trans (hscale l hl)
        have hre : |(flagScales (stableBaseExtension D) x l).re| ≤ s + 1 := by
          obtain ⟨h1, h2⟩ := abs_le.mp hdiff
          obtain ⟨h3, h4⟩ := abs_le.mp hre0
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        calc r.exponent l * (flagScales (stableBaseExtension D) x l).re
            ≤ |r.exponent l * (flagScales (stableBaseExtension D) x l).re| := le_abs_self _
          _ = |r.exponent l| * |(flagScales (stableBaseExtension D) x l).re| := abs_mul _ _
          _ ≤ |r.exponent l| * (s + 1) := mul_le_mul_of_nonneg_left hre (abs_nonneg _)
      · have h0 : r.exponent l = 0 := r.no_earlier l (not_le.mp hl)
        simp [h0]
    have hS : ∑ l, ((r.exponent l : ℂ) * flagScales (stableBaseExtension D) x l).re
        ≤ d * (s + 1) := by
      rw [hd, Finset.sum_mul]
      exact Finset.sum_le_sum fun l _ => hterm l
    rw [Complex.norm_exp, Complex.re_sum]
    refine (Real.exp_le_exp.mpr hS).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [hcs]
  exact hjet s hs _ x₀ hana hbound wd hwd

end Hilbert16.OneRateLayers
