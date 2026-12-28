import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.AnalyticStepBound
import Hilbert16.OneRateLayers.Pending.AnalyticStepHolo
import Hilbert16.OneRateLayers.Pending.AnalyticStepReal
import Hilbert16.OneRateLayers.Pending.ConjAnalytic
import Hilbert16.OneRateLayers.Pending.CpowHalfNormSq
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.ExponentialPolarJetBound
import Hilbert16.OneRateLayers.Pending.SourceLoss.Common
import Hilbert16.OneRateLayers.Pending.SourceLoss.RuleLoss
import Hilbert16.OneRateLayers.Pending.SqrtNear
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LatePointMotion
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LeadScaleMotionRel
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixLeadModulus
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ProportionPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.SourceLoss.Common
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableJetGevreyWide
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # Eventual logarithmic losses of stable cutoff sources -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- The exponentially shrunken radius lies below the bidisk radius at `exp s`
once the leading scale is at most `exp s`. -/
private lemma rule_radius_comparison {C₀ ε₀ ε L s c' : ℝ} {p : ℕ}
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

set_option maxHeartbeats 800000 in
/-- Independent-variable logarithmic jet bound for the truncation cutoff weight
at degree zero. -/
private theorem stableTruncationWeight_logJetBound (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.stable S C) D) (Nw : ℕ) (j : Fin m)
    (hσ : j.val ≤ stableInverseIndex A) (κ : ℕ) :
    ∃ Kw : ℝ, 0 ≤ Kw ∧ ∀ s : ℝ, 0 ≤ s →
      ∀ x₀ : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (stableChartRadius A) →
        (∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ Real.exp s) →
        0 < ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ →
        ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ ≤ Real.exp s →
        ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ Nw →
          logPlusNorm (complexIndependentJet wd
            (fun x => (stableTruncationWeight X C word A (stableChartExtension A) κ 0 x : ℂ)) x₀) ≤
            Kw * s + Kw := by
  classical
  obtain ⟨C₀, hC₀1, hmot⟩ := stableLatePoint_motion A
  obtain ⟨C₁, hC₁, hlead⟩ := stableLeadScale_motion_rel A (stableBaseExtension D) j.val hσ
  set i := stableLeadNode A with hidef
  set A₀ := stableLeadCoeff A with hA₀def
  have hA₀pos : 0 < A₀ := stableLeadCoeff_pos A
  set p := stableProportion X C word κ with hpdef
  have hp : 0 < p := (stableProportion_pos X C word κ).1
  set ε₀ := min 1 (min (1 / (24 * C₁)) (Real.pi / (12 * p * A₀ * C₁))) with hε₀def
  have hε₀0 : 0 < ε₀ := by
    have := Real.pi_pos
    rw [hε₀def]
    refine lt_min one_pos (lt_min (by positivity) (by positivity))
  have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀C : ε₀ ≤ 1 / (24 * C₁) := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀π : ε₀ ≤ Real.pi / (12 * p * A₀ * C₁) := (min_le_right _ _).trans (min_le_right _ _)
  have hC0 : 0 < C₀ := lt_of_lt_of_le one_pos hC₀1
  have hden : 0 < 2 * C₀ ^ (m + 1) := mul_pos two_pos (pow_pos hC0 _)
  let ε : ℝ := min 1 (ε₀ / (2 * C₀ ^ (m + 1)))
  have hεpos : 0 < ε := lt_min one_pos (div_pos hε₀0 hden)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεle : ε ≤ ε₀ / (2 * C₀ ^ (m + 1)) := min_le_right _ _
  let c' : ℝ := (m : ℝ) + 2
  have hc'0 : 0 ≤ c' := by positivity
  obtain ⟨Kw, hKw0, hKexp⟩ :=
    exists_expPolarBall_logJetBound (d := n + k) Nw ε 2 c' hεpos hε₁ (by norm_num) hc'0
  refine ⟨Kw, hKw0, ?_⟩
  intro s hs x₀ hx₀ hWx hZ₀pos hZ₀exp wd hwd
  let W := Real.exp s
  have hW : 1 ≤ W := Real.one_le_exp hs
  set Z₀ := ‖flagScales (stableChartExtension A) x₀ i‖ with hZ₀def
  set εm := ε₀ / (1 + Z₀) with hεmdef
  have hεm0 : 0 < εm := by rw [hεmdef]; positivity
  have hεm_le : εm ≤ ε₀ := by
    rw [hεmdef]
    exact div_le_self hε₀0.le (by linarith)
  have hεm1 : εm ≤ 1 := hεm_le.trans hε₀1
  set r := ε₀ / ((C₀ * W) ^ (m + 1) * (1 + Z₀)) with hrdef
  have hr_eq : r = εm / (C₀ * W) ^ (m + 1) := by
    rw [hrdef, hεmdef, div_div]
    congr 1
    ring
  have hεm_24 : C₁ * εm ≤ 1 / 24 := by
    have h1 : C₁ * εm ≤ C₁ * ε₀ := mul_le_mul_of_nonneg_left hεm_le hC₁.le
    have h2 : C₁ * ε₀ ≤ 1 / 24 := by
      have h := hε₀C
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 24 * C₁)] at h
      nlinarith
    linarith
  have hεm_C : εm * C₁ ≤ 1 := by linarith
  set δ_lead := C₁ * εm * Z₀ with hδleaddef
  have hδlead0 : 0 ≤ δ_lead := by rw [hδleaddef]; positivity
  have hδZ : δ_lead ≤ Z₀ / 24 := by
    rw [hδleaddef]
    nlinarith [hεm_24, hZ₀pos.le]
  have hδ_ε : δ_lead ≤ C₁ * ε₀ := by
    rw [hδleaddef, hεmdef]
    have h1 : ε₀ / (1 + Z₀) * Z₀ ≤ ε₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [hε₀0.le, hZ₀pos.le]
    nlinarith [h1, hC₁.le]
  have hδπ : 3 * p * A₀ * δ_lead ≤ Real.pi / 4 := by
    have h1 : 3 * p * A₀ * C₁ * ε₀ ≤ Real.pi / 4 := by
      have h := hε₀π
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 12 * p * A₀ * C₁)] at h
      nlinarith
    have h2 : 3 * p * A₀ * δ_lead ≤ 3 * p * A₀ * (C₁ * ε₀) :=
      mul_le_mul_of_nonneg_left hδ_ε (by positivity)
    nlinarith [h1, h2]
  have hmotion : ∀ x, ‖x - x₀‖ < r →
      complexOrdinaryPart x ∈ (stableBaseExtension D).domain ∧
      ‖flagScales (stableBaseExtension D) x i - flagScales (stableBaseExtension D) x₀ i‖ ≤ δ_lead := by
    intro x hd
    rw [hr_eq] at hd
    obtain ⟨hxo, -, -, hbgc, -, hscC, -⟩ := hmot j W εm hW hεm0 hεm1 x₀ x hx₀ hWx hd
    have hδ : ‖flagScales (stableBaseExtension D) x i - flagScales (stableBaseExtension D) x₀ i‖ ≤ δ_lead :=
      hlead εm x₀ x hεm0.le hεm_C hbgc (fun l hl => hscC l (Fin.le_iff_val_le_val.mpr hl))
    exact ⟨hxo.1.1, hδ⟩
  set Zi : ComplexSpace (n + k) → ℂ := fun x => flagScales (stableBaseExtension D) x i with hZidef
  have hZi0 : ‖Zi x₀‖ = Z₀ := rfl
  set sq : ComplexSpace (n + k) × ComplexSpace (n + k) → ℂ :=
    fun pr => (Zi pr.1 * star (Zi (star pr.2))) ^ (1 / 2 : ℂ) with hsqdef
  set Ψ₀ : ComplexSpace (n + k) × ComplexSpace (n + k) → ℂ :=
    fun pr => analyticStepC ((p : ℂ) * ((A₀ : ℂ) * sq pr) - (0 : ℕ)) with hΨ₀def
  have hbi : ∀ pr ∈ Metric.ball (x₀, star x₀) r, ‖pr.1 - x₀‖ < r ∧ ‖star pr.2 - x₀‖ < r := by
    intro pr hpr
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hpr
    refine ⟨hpr.1, ?_⟩
    have h : star pr.2 - x₀ = star (pr.2 - star x₀) := by rw [star_sub, star_star]
    rw [h, norm_star]
    exact hpr.2
  have hw : ∀ pr ∈ Metric.ball (x₀, star x₀) r,
      ‖Zi pr.1 * star (Zi (star pr.2)) - (Z₀ : ℂ) ^ 2‖ ≤ 3 * δ_lead * Z₀ := by
    intro pr hpr
    obtain ⟨h1, h2⟩ := hbi pr hpr
    obtain ⟨-, hda⟩ := hmotion pr.1 h1
    obtain ⟨-, hdb⟩ := hmotion (star pr.2) h2
    have hda' : ‖Zi pr.1 - Zi x₀‖ ≤ δ_lead := hda
    have hdb' : ‖Zi (star pr.2) - Zi x₀‖ ≤ δ_lead := hdb
    have hZ : (Z₀ : ℂ) ^ 2 = Zi x₀ * star (Zi x₀) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hZi0]
      norm_cast
    have hexp : Zi pr.1 * star (Zi (star pr.2)) - Zi x₀ * star (Zi x₀) =
        (Zi pr.1 - Zi x₀) * star (Zi x₀) + Zi x₀ * star (Zi (star pr.2) - Zi x₀) +
          (Zi pr.1 - Zi x₀) * star (Zi (star pr.2) - Zi x₀) := by
      rw [star_sub]; ring
    rw [hZ, hexp]
    have hn1 : ‖(Zi pr.1 - Zi x₀) * star (Zi x₀)‖ ≤ δ_lead * Z₀ := by
      rw [norm_mul, norm_star, hZi0]
      exact mul_le_mul_of_nonneg_right hda' hZ₀pos.le
    have hn2 : ‖Zi x₀ * star (Zi (star pr.2) - Zi x₀)‖ ≤ Z₀ * δ_lead := by
      rw [norm_mul, norm_star, hZi0]
      exact mul_le_mul_of_nonneg_left hdb' hZ₀pos.le
    have hn3 : ‖(Zi pr.1 - Zi x₀) * star (Zi (star pr.2) - Zi x₀)‖ ≤ δ_lead * δ_lead := by
      rw [norm_mul, norm_star]
      exact mul_le_mul hda' hdb' (norm_nonneg _) hδlead0
    calc _ ≤ ‖(Zi pr.1 - Zi x₀) * star (Zi x₀) +
          Zi x₀ * star (Zi (star pr.2) - Zi x₀)‖ +
          ‖(Zi pr.1 - Zi x₀) * star (Zi (star pr.2) - Zi x₀)‖ := norm_add_le _ _
      _ ≤ δ_lead * Z₀ + Z₀ * δ_lead + δ_lead * δ_lead := by
          have := norm_add_le ((Zi pr.1 - Zi x₀) * star (Zi x₀))
            (Zi x₀ * star (Zi (star pr.2) - Zi x₀))
          linarith
      _ ≤ 3 * δ_lead * Z₀ := by
        nlinarith [mul_le_mul_of_nonneg_left hδZ hδlead0, mul_nonneg hδlead0 hZ₀pos.le, hZ₀pos]
  have hsqb : ∀ pr ∈ Metric.ball (x₀, star x₀) r, ‖sq pr - (Z₀ : ℂ)‖ ≤ 3 * δ_lead := by
    intro pr hpr
    have h := norm_cpow_half_sub_le (Zi pr.1 * star (Zi (star pr.2))) hZ₀pos
    calc ‖sq pr - (Z₀ : ℂ)‖ ≤ ‖Zi pr.1 * star (Zi (star pr.2)) - (Z₀ : ℂ) ^ 2‖ / Z₀ := h
      _ ≤ 3 * δ_lead * Z₀ / Z₀ := div_le_div_of_nonneg_right (hw pr hpr) hZ₀pos.le
      _ = 3 * δ_lead := by rw [mul_div_assoc, div_self hZ₀pos.ne', mul_one]
  have hvim : ∀ z : ℂ, ((p : ℂ) * ((A₀ : ℂ) * z) - (0 : ℕ)).im = p * A₀ * z.im := by
    intro z
    simp
    ring
  have hvIm : ∀ pr ∈ Metric.ball (x₀, star x₀) r,
      |((p : ℂ) * ((A₀ : ℂ) * sq pr) - (0 : ℕ)).im| ≤ Real.pi / 4 := by
    intro pr hpr
    rw [hvim]
    have h1 : |(sq pr).im| ≤ 3 * δ_lead := by
      have h2 : (sq pr).im = (sq pr - (Z₀ : ℂ)).im := by simp
      rw [h2]
      exact (Complex.abs_im_le_norm _).trans (hsqb pr hpr)
    rw [abs_mul, abs_of_nonneg (mul_nonneg hp.le hA₀pos.le)]
    calc p * A₀ * |(sq pr).im| ≤ p * A₀ * (3 * δ_lead) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hp.le hA₀pos.le)
      _ = 3 * p * A₀ * δ_lead := by ring
      _ ≤ Real.pi / 4 := hδπ
  have hΨb : ∀ pr ∈ Metric.ball (x₀, star x₀) r, ‖Ψ₀ pr‖ ≤ 2 :=
    fun pr hpr => norm_analyticStepC_le (hvIm pr hpr)
  have hanal : AnalyticOnNhd ℂ Ψ₀ (Metric.ball (x₀, star x₀) r) := by
    intro pr hpr
    obtain ⟨h1, h2⟩ := hbi pr hpr
    obtain ⟨hxE, -⟩ := hmotion pr.1 h1
    obtain ⟨hyE, -⟩ := hmotion (star pr.2) h2
    have hZiA : AnalyticAt ℂ Zi pr.1 :=
      analyticOnNhd_flagScales (stableBaseExtension D) i pr.1 hxE
    have hstarA : AnalyticAt ℂ (fun y => star (Zi (star y))) pr.2 :=
      analyticOnNhd_star_comp_star (analyticOnNhd_flagScales (stableBaseExtension D) i) pr.2 hyE
    have hbase : AnalyticAt ℂ
        (fun pr : ComplexSpace (n + k) × ComplexSpace (n + k) =>
          Zi pr.1 * star (Zi (star pr.2))) pr :=
      (hZiA.comp analyticAt_fst).mul (hstarA.comp analyticAt_snd)
    have hslit : Zi pr.1 * star (Zi (star pr.2)) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left
      have h := hw pr hpr
      have h3 : |(Zi pr.1 * star (Zi (star pr.2)) - (Z₀ : ℂ) ^ 2).re| ≤
          3 * δ_lead * Z₀ := (Complex.abs_re_le_norm _).trans h
      have h4 : ((Z₀ : ℂ) ^ 2).re = Z₀ ^ 2 := by norm_cast
      rw [Complex.sub_re, h4] at h3
      nlinarith [abs_le.mp h3, hδZ, hZ₀pos]
    have hsqA : AnalyticAt ℂ sq pr := hbase.cpow analyticAt_const hslit
    have hvA : AnalyticAt ℂ (fun pr => (p : ℂ) * ((A₀ : ℂ) * sq pr) - (0 : ℕ)) pr :=
      (analyticAt_const.mul (analyticAt_const.mul hsqA)).sub analyticAt_const
    have him : |((p : ℂ) * ((A₀ : ℂ) * sq pr) - (0 : ℕ)).im| ≤ Real.pi / 4 := hvIm pr hpr
    have hstep : AnalyticAt ℂ analyticStepC ((p : ℂ) * ((A₀ : ℂ) * sq pr) - (0 : ℕ)) :=
      analyticOnNhd_analyticStepC _ (lt_of_le_of_lt him (by linarith [Real.pi_pos]))
    exact AnalyticAt.comp (g := analyticStepC)
      (f := fun pr => (p : ℂ) * ((A₀ : ℂ) * sq pr) - (0 : ℕ)) hstep hvA
  have hr := rule_radius_comparison hC₀1 hε₀0 hεle hs hZ₀pos.le hZ₀exp le_rfl
  have hA' : AnalyticOnNhd ℂ Ψ₀ (Metric.ball (x₀, star x₀) (ε * Real.exp (-(c' * s)))) :=
    hanal.mono (Metric.ball_subset_ball hr)
  have hEq' : ∀ x ∈ Metric.ball x₀ (ε * Real.exp (-(c' * s))),
      (stableTruncationWeight X C word A (stableChartExtension A) κ 0 x : ℂ) = Ψ₀ (x, star x) := by
    intro x _hx
    have hsqx : sq (x, star x) = (‖Zi x‖ : ℂ) := by
      simp only [hsqdef, star_star]
      exact cpow_half_mul_star (Zi x)
    simp only [stableTruncationWeight, stableLeadModulus, hΨ₀def, hsqx]
    rw [← analyticStepC_ofReal]
    congr 1
    push_cast
    rfl
  have hBd' : ∀ pr ∈ Metric.ball (x₀, star x₀) (ε * Real.exp (-(c' * s))),
      ‖Ψ₀ pr‖ ≤ 2 * Real.exp (c' * s) := by
    intro pr hpr
    have hexp : 1 ≤ Real.exp (c' * s) := Real.one_le_exp (mul_nonneg hc'0 hs)
    exact (hΨb pr (Metric.ball_subset_ball hr hpr)).trans (by linarith)
  exact hKexp s hs (fun x => (stableTruncationWeight X C word A (stableChartExtension A) κ 0 x : ℂ))
    Ψ₀ x₀ hA' hEq' hBd' wd hwd

/-- Jets of the source cutoff rule have logarithmic size negligible relative to the leading cost.
The request fixes the derivative order before δ; fixed powers of the leading modulus have
logarithm negligible relative to that modulus after a numerical comparison.
Source: `07-regular.tex:519–524`; `04-calculus.tex:455–489`. -/
theorem stable_rule_loss_eventually (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun K H =>
      ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
        (stableRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        stableLabelPrefix X C A word sign j α → j.val ≤ stableInverseIndex A →
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ∀ (c : (stableCore X C hC A word).Cutoff), c = (stableCharge A α, 0) →
            ∀ word'' ∈ (stableRequestPlan X C hC A word R').working.derivatives,
              logPlusNorm (((E' i).cutoff c).jet word'' z) ≤
                δ * ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖ + K := by
  classical
  let W := (stableRequestPlan X C hC A word R').working
  let L := {p : Bool × PacketLabel m // p ∈ requestedMainLabels W}
  let Nw := W.derivatives.sup List.length
  let κOf : L → ℕ := fun p =>
    Fin.lastCases (motive := fun q => Space q.val → ℕ) (fun _ => 0)
      (fun _ α => stableCharge A α) p.val.2.1 p.val.2.2
  have hlocal : ∀ (j : Fin m) (p : L), ∃ Kw : ℝ, 0 ≤ Kw ∧
      (j.val ≤ stableInverseIndex A →
        ∀ s : ℝ, 0 ≤ s →
          ∀ x₀ : ComplexSpace (n + k),
            complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (stableChartRadius A) →
            (∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ Real.exp s) →
            0 < ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ →
            ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ ≤ Real.exp s →
            ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ Nw →
              logPlusNorm (complexIndependentJet wd
                (fun x => (stableTruncationWeight X C word A (stableChartExtension A) (κOf p) 0 x : ℂ)) x₀) ≤
                Kw * s + Kw) := by
    intro j p
    by_cases hσ : j.val ≤ stableInverseIndex A
    · obtain ⟨Kw, hKw, hb⟩ := stableTruncationWeight_logJetBound X C word A Nw j hσ (κOf p)
      exact ⟨Kw, hKw, fun _ => hb⟩
    · exact ⟨0, le_rfl, fun h => absurd h hσ⟩
  choose Kw hKw hbound using hlocal
  let Kall : ℝ := ∑ j : Fin m, ∑ p : L, Kw j p
  have hKall : 0 ≤ Kall :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun p _ => hKw j p
  have hKle : ∀ (j : Fin m) (p : L), Kw j p ≤ Kall := by
    intro j p
    refine (Finset.single_le_sum (fun q _ => hKw j q) (Finset.mem_univ p)).trans ?_
    exact Finset.single_le_sum
      (f := fun q : Fin m => ∑ r : L, Kw q r)
      (fun q _ => Finset.sum_nonneg fun r _ => hKw q r) (Finset.mem_univ j)
  let δ' : ℝ := δ / (Kall + 1)
  have hδ' : 0 < δ' := div_pos hδ (by linarith)
  obtain ⟨K₁, H₀, hH₀, hscale⟩ := stable_retained_scale_loss_eventually X C hC A word R' T hrooms
    δ' hδ'
  let Kconst : ℝ := Kall * (1 + δ' + |Real.log δ'|) + Kall
  refine ⟨max K₁ Kconst, H₀, hH₀, ?_⟩
  intro K' H hK' hH i sign j α hlab hprefix hσ z hz hready c hc word'' hword''
  have hK₁ : K₁ ≤ K' := (le_max_left _ _).trans hK'
  have hKconst : Kconst ≤ K' := (le_max_right _ _).trans hK'
  let x₀ := (T.test i).input z
  let Zlead := ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖
  have hZlead_nonneg : 0 ≤ Zlead := norm_nonneg _
  let s : ℝ := δ' * Zlead + (1 + δ' + |Real.log δ'|)
  have hs : 0 ≤ s := by positivity
  have hball : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (stableChartRadius A) :=
    input_ordinary_mem_chartBall_stable X C hC A word R' (T.test i) sign j hz
  have hinput := flagScales_input_eq_scale (stableChartExtension A) (T.test i) hz
    ((hrooms i).1 sign j z hz)
  have hsc : ∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ Real.exp s := by
    intro l hjl
    apply norm_le_exp_of_logPlusNorm
    have h1 := hscale K' H hK₁ hH i sign j z hprefix.2.2 hσ hz hready l hjl
    rw [← hinput l] at h1
    have h2 : 0 ≤ |(flagScales (stableChartExtension A) x₀ l).re| := abs_nonneg _
    have h3 : 0 ≤ δ' + |Real.log δ'| := by positivity
    dsimp only [s, Zlead, x₀]
    linarith
  have hZlead_pos : 0 < Zlead := by
    dsimp only [Zlead, x₀]
    rw [hinput (stableLeadNode A), BandDetermination.scale, Complex.norm_exp]
    exact Real.exp_pos _
  have hZlead_exp : Zlead ≤ Real.exp s := by
    apply norm_le_exp_of_logPlusNorm
    have h := logPlusNorm_le_mul_norm_add hδ' (flagScales (stableChartExtension A) x₀ (stableLeadNode A))
    dsimp only [s, Zlead, x₀]
    linarith
  have hz_pre : z ∈ chartPreimage (T.test i) (stableChartExtension A).domain :=
    ⟨((T.test i).room_ordinary_range hz).1,
      stableRequestPlan_chart X C hC A word R' ((T.test i).room_ordinary_range hz).2⟩
  have hcut := (hE i).cutoff_jet c (none : FlagLift F) word'' z hz_pre
  rw [hcut]
  subst hc
  let pp : L := ⟨(sign, ⟨j.castSucc, α⟩), mem_requestedMainLabels.mpr hlab⟩
  have hκpp : κOf pp = stableCharge A α := by
    simp [κOf, pp]
  have hval : ((stableJet X C hC A word).cutoff (stableCharge A α, 0)).value (none : FlagLift F) =
      fun x => (stableTruncationWeight X C word A (stableChartExtension A) (κOf pp) 0 x : ℂ) := by
    rw [hκpp]
    rfl
  rw [hval]
  have hjet := (hbound j pp hσ s hs x₀ hball hsc hZlead_pos hZlead_exp word''
    (Finset.le_sup hword'')).trans
    (add_le_add (mul_le_mul_of_nonneg_right (hKle j pp) hs) (hKle j pp))
  have hKall_le : Kall * δ' ≤ δ := by
    dsimp only [δ']
    rw [mul_div_left_comm]
    exact mul_le_of_le_one_right hδ.le ((div_le_one (by linarith)).mpr (by linarith))
  have hmul : Kall * δ' * Zlead ≤ δ * Zlead :=
    mul_le_mul_of_nonneg_right hKall_le hZlead_nonneg
  calc logPlusNorm (complexIndependentJet word''
        (fun x => (stableTruncationWeight X C word A (stableChartExtension A) (κOf pp) 0 x : ℂ)) x₀)
      ≤ Kall * s + Kall := hjet
    _ = Kall * δ' * Zlead + Kconst := by dsimp only [s, Kconst]; ring
    _ ≤ δ * Zlead + K' := add_le_add hmul hKconst

end Hilbert16.OneRateLayers
