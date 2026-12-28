import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChartDataRoomGerm
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
import Hilbert16.OneRateLayers.Pending.LatePointMotion
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.ExponentialBallJetBound
/-! # Logarithmic bounds for normalization jets -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {a : ℕ} {K : ScalarKernel a} {C : LayerCertificate K S}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Use layerLatePoint_motion with W=exp(s), epsilon=1: on its ball the retained
scales move by at most 1. Put q=m+1, d=sum(abs r.exponent), c=q+d,
epsilon=C0^(-q), M=exp(d). The smaller radius epsilon*exp(-c*s) lies in that
ball. Earlier exponents vanish by r.no_earlier, so the real exponent is at
most d*(s+1), giving norm at most M*exp(c*s). Holomorphy follows from
analyticOnNhd_flagScales on the base extension. Apply exists_expBall_logJetBound.
Source: `04-calculus.tex:95–109,245–313,315–354`. -/
theorem layerNormalization_logJetBound (A : PrimitiveFlagMap (.layer S C) D)
    (r : NormalizationRequest m) (Nw : ℕ) :
    ∃ Kn : ℝ, 0 ≤ Kn ∧ ∀ (s : ℝ), 0 ≤ s → ∀ x₀ : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (layerChartRadius A) →
      (∀ l, r.band ≤ l → |(flagScales (layerChartExtension A) x₀ l).re| +
        logPlusNorm (flagScales (layerChartExtension A) x₀ l) ≤ s) →
      ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ Nw →
        logPlusNorm (complexIndependentJet wd
          (fun x => Complex.exp (∑ l, (r.exponent l : ℂ) *
            flagScales (layerChartExtension A) x l)) x₀) ≤ Kn * s + Kn := by
  classical
  obtain ⟨C₀, hC₀, hmot⟩ := layerLatePoint_motion A
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  set dAbs : ℝ := ∑ l : Fin m, |r.exponent l| with hdAbs
  have hdAbs0 : 0 ≤ dAbs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set c : ℝ := (m + 1 : ℝ) + dAbs with hcdef
  have hc0 : 0 ≤ c := by positivity
  set ε : ℝ := (C₀ ^ (m + 1))⁻¹ with hεdef
  have hε : 0 < ε := inv_pos.mpr (pow_pos hC₀pos _)
  have hε₁ : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hC₀)
  set M : ℝ := Real.exp dAbs with hMdef
  have hM0 : 0 ≤ M := (Real.exp_pos _).le
  obtain ⟨Kn, hKn, hjet⟩ :=
    exists_expBall_logJetBound (d := n + k) Nw ε M c hε hε₁ hM0 hc0
  refine ⟨Kn, hKn, ?_⟩
  intro s hs x₀ hx₀ hscale wd hwd
  have hW : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hnorm : ∀ l, r.band ≤ l →
      ‖flagScales (layerChartExtension A) x₀ l‖ ≤ Real.exp s := by
    intro l hl
    have hlog : logPlusNorm (flagScales (layerChartExtension A) x₀ l) ≤ s := by
      have hsum := hscale l hl
      have hnn : 0 ≤ |(flagScales (layerChartExtension A) x₀ l).re| := abs_nonneg _
      linarith
    calc
      ‖flagScales (layerChartExtension A) x₀ l‖
          ≤ max 1 ‖flagScales (layerChartExtension A) x₀ l‖ := le_max_right _ _
      _ = Real.exp (logPlusNorm (flagScales (layerChartExtension A) x₀ l)) := by
          rw [logPlusNorm, Real.exp_log (by positivity)]
      _ ≤ Real.exp s := Real.exp_le_exp.mpr hlog
  have hbase : 1 / (C₀ * Real.exp s) ^ (m + 1) =
      ε * Real.exp (-((m + 1 : ℕ) * s)) := by
    rw [Real.exp_neg, Real.exp_nat_mul]
    simp only [ε, mul_pow, one_div, mul_inv]
  have hcs : c * s = ((m + 1 : ℕ) : ℝ) * s + dAbs * s := by
    have hcoe : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by norm_cast
    simp only [c, hcoe]
    ring
  have hrad : ε * Real.exp (-(c * s)) ≤ 1 / (C₀ * Real.exp s) ^ (m + 1) := by
    have hsplit : ε * Real.exp (-(c * s)) =
        (1 / (C₀ * Real.exp s) ^ (m + 1)) * Real.exp (-(dAbs * s)) := by
      rw [hcs, neg_add, Real.exp_add, ← mul_assoc, ← hbase]
    calc
      ε * Real.exp (-(c * s))
          = (1 / (C₀ * Real.exp s) ^ (m + 1)) * Real.exp (-(dAbs * s)) := hsplit
      _ ≤ (1 / (C₀ * Real.exp s) ^ (m + 1)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ ?_
          · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hdAbs0 hs))
          · positivity
      _ = 1 / (C₀ * Real.exp s) ^ (m + 1) := by rw [mul_one]
  have hfacts : ∀ x ∈ Metric.ball x₀ (ε * Real.exp (-(c * s))),
      complexOrdinaryPart x ∈ (layerBaseChartData A).ordinaryDomain ∧
      ∀ l, r.band ≤ l → ‖flagScales (layerChartExtension A) x l -
        flagScales (layerChartExtension A) x₀ l‖ ≤ 1 := by
    intro x hx
    have hdist : ‖x - x₀‖ < 1 / (C₀ * Real.exp s) ^ (m + 1) := by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      exact lt_of_lt_of_le hx hrad
    obtain ⟨hord, -, -, -, -, hsc, -⟩ :=
      hmot r.band (Real.exp s) 1 hW one_pos le_rfl x₀ x hx₀ hnorm hdist
    exact ⟨hord, hsc⟩
  let f : ComplexSpace (n + k) → ℂ :=
    fun x => Complex.exp (∑ l, (r.exponent l : ℂ) *
      flagScales (layerChartExtension A) x l)
  have hana : AnalyticOnNhd ℂ f (Metric.ball x₀ (ε * Real.exp (-(c * s)))) := by
    intro x hx
    have hord := (hfacts x hx).1
    rw [LayerChartData.ordinaryDomain] at hord
    refine AnalyticAt.cexp ?_
    refine Finset.analyticAt_fun_sum Finset.univ fun l _ => ?_
    exact (analyticAt_const (v := (r.exponent l : ℂ))).mul
      (analyticOnNhd_flagScales (layerBaseExtension D) l x hord.1.1)
  have hbnd : ∀ x ∈ Metric.ball x₀ (ε * Real.exp (-(c * s))),
      ‖f x‖ ≤ M * Real.exp (c * s) := by
    intro x hx
    have hterm : ∀ l, ((r.exponent l : ℂ) *
        flagScales (layerChartExtension A) x l).re ≤ |r.exponent l| * (s + 1) := by
      intro l
      by_cases hl : r.band ≤ l
      · have hdiff := (hfacts x hx).2 l hl
        have hreDiff : |(flagScales (layerChartExtension A) x l).re -
            (flagScales (layerChartExtension A) x₀ l).re| ≤ 1 := by
          rw [← Complex.sub_re]
          exact (Complex.abs_re_le_norm _).trans hdiff
        have hre0 : |(flagScales (layerChartExtension A) x₀ l).re| ≤ s := by
          have hsum := hscale l hl
          have hnn : 0 ≤ logPlusNorm (flagScales (layerChartExtension A) x₀ l) := by
            rw [logPlusNorm]
            exact Real.log_nonneg (le_max_left _ _)
          linarith
        have habs : |(flagScales (layerChartExtension A) x l).re| ≤ s + 1 := by
          have h := abs_add_le (flagScales (layerChartExtension A) x₀ l).re
            ((flagScales (layerChartExtension A) x l).re -
              (flagScales (layerChartExtension A) x₀ l).re)
          have hcancel : (flagScales (layerChartExtension A) x₀ l).re +
              ((flagScales (layerChartExtension A) x l).re -
                (flagScales (layerChartExtension A) x₀ l).re) =
              (flagScales (layerChartExtension A) x l).re := by ring
          rw [hcancel] at h
          linarith
        rw [Complex.re_ofReal_mul]
        calc
          r.exponent l * (flagScales (layerChartExtension A) x l).re
              ≤ |r.exponent l * (flagScales (layerChartExtension A) x l).re| :=
                le_abs_self _
          _ = |r.exponent l| * |(flagScales (layerChartExtension A) x l).re| := abs_mul _ _
          _ ≤ |r.exponent l| * (s + 1) :=
              mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      · have hz : r.exponent l = 0 := r.no_earlier l (not_le.mp hl)
        rw [hz]
        simp [Complex.ofReal_zero, Complex.zero_re, abs_zero]
    have hRe : (∑ l, (r.exponent l : ℂ) *
        flagScales (layerChartExtension A) x l).re ≤ dAbs + c * s := by
      calc
        (∑ l, (r.exponent l : ℂ) * flagScales (layerChartExtension A) x l).re
            = ∑ l, ((r.exponent l : ℂ) *
                flagScales (layerChartExtension A) x l).re := by
              rw [Complex.re_sum]
        _ ≤ ∑ l, |r.exponent l| * (s + 1) := Finset.sum_le_sum fun l _ => hterm l
        _ = (∑ l, |r.exponent l|) * (s + 1) := by rw [← Finset.sum_mul]
        _ = dAbs * (s + 1) := by rfl
        _ = dAbs * s + dAbs := by ring
        _ ≤ c * s + dAbs := by
            have hdle : dAbs ≤ c := by
              rw [hcdef]
              linarith
            have hmul : dAbs * s ≤ c * s := mul_le_mul_of_nonneg_right hdle hs
            linarith
        _ = dAbs + c * s := by ring
    simp only [f]
    rw [Complex.norm_exp]
    apply le_of_le_of_eq (Real.exp_le_exp.mpr hRe)
    rw [Real.exp_add, hMdef]
  exact hjet s hs f x₀ hana hbnd wd hwd

end Hilbert16.OneRateLayers
