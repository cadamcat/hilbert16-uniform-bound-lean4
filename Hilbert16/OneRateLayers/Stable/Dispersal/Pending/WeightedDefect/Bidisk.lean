import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
import Hilbert16.OneRateLayers.Pending.WeightedDefectIndependent
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.InverseClockArgument
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ProportionPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableJetGevreyWide
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.AnalyticKernels
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.Extraction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.Motion
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # Exponential decay of the conjugate derivative of stable prefixes -/

noncomputable section

namespace Hilbert16.OneRateLayers.StableWeightedDefect

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

abbrev radius (m : ℕ) (C₀ ε₀ c W s Z : ℝ) : ℝ :=
  ε₀ * Real.exp (-(c * s)) / ((C₀ * W) ^ (m + 1) * (1 + Z))

/-- On a small polarized neighborhood, only the analytic step contributes to the
conjugate derivative, and its Gevrey-weighted derivative decays exponentially. -/
theorem bidisk (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (j : Fin m) (α : Space j.val)
    (hl : (stableLeadNode A).val < j.val) (hσ : j.val ≤ stableInverseIndex A) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ ε₀ c M γ : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ c ∧ 1 ≤ M ∧ 0 < γ ∧
      ∀ W s : ℝ, 1 ≤ W → 0 ≤ s → ∀ x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val,
        (∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ W) →
        (∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| ≤ s) →
        η ≤ ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ →
        (∀ t, ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j.val t →
          ‖((stablePresentation X C word (stableChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤ W) →
        let Z₀ := ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖
        let r := radius m C₀ ε₀ c W s Z₀
        AnalyticOnNhd ℂ (stablePolarizedPrefix X C word A j.val j.isLt.le α) (Metric.ball (x₀, star x₀) r) ∧
        (∀ x ∈ Metric.ball x₀ r, stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α x =
          stablePolarizedPrefix X C word A j.val j.isLt.le α (x, star x)) ∧
        ∀ pt ∈ Metric.ball (x₀, star x₀) (r / 2), ∀ e : ComplexSpace (n + k), ‖e‖ ≤ 1 →
          ‖fderiv ℂ (stablePolarizedPrefix X C word A j.val j.isLt.le α) pt (0, e)‖ ≤
            M * Real.exp (c * s) * ((1 + Z₀) / r) * Real.exp (-(γ * Z₀)) := by
  classical
  let Yb := stableBaseChartData A
  let Y₂ := wideData A
  have hρ := stableChartRadius_pos A
  have h2ρ : 0 < 2 * stableChartRadius A := by positivity
  have hball : Metric.ball (complexify b) (2 * (2 * stableChartRadius A)) ⊆ Yb.ordinaryDomain := by
    simpa [Yb, show 2 * (2 * stableChartRadius A) = 4 * stableChartRadius A by ring]
      using ball_stableChartRadius A
  obtain ⟨K₀, hK₀⟩ := StableChartData.exists_restrict_clock_bound Yb h2ρ hball
  obtain ⟨K₁, hK₁⟩ := exists_stableFactor_restrict_bound Yb h2ρ hball
  obtain ⟨Nn, Ct0, ce, hCt0, hce, hext⟩ := extraction_bound X C word Y₂ j α hl hσ K₀ K₁ hK₀ hK₁
  let κ := stableCharge A α
  let p := stableProportion X C word κ
  let A₀ := stableLeadCoeff A
  let Gg := (exists_stableJetCoefficient_gevrey_wide X C word κ).choose
  have hGg : 0 < Gg := (exists_stableJetCoefficient_gevrey_wide X C word κ).choose_spec.1
  obtain ⟨hp, hpG⟩ := stableProportion_pos X C word κ
  have hA₀ : 0 < A₀ := stableLeadCoeff_pos A
  obtain ⟨Sθ, cθ, hcθ, htail⟩ := (analyticKernel% IndepTail.tail_bound) Gg p (A₀ * η) Nn hGg hp hpG (by positivity)
  obtain ⟨Cm, εm, cm, hCm, hεm, hcm, hmot⟩ := motion X C word A j hσ κ hη
  obtain ⟨Cb, εb, Mb, cb, hCb, hεb, hMb, hcb, hb⟩ := stablePrefixWeighted_bidisk X C word A j α hl hσ hη
  let C₀ := max Cm Cb
  let ε₀ := min εm εb
  let c := max cm (max cb ce)
  let M := max 1 (500 * Ct0 * Real.exp (2 * ce) * max Sθ 0 * (3 * p * A₀))
  let γ := cθ * (p * A₀ / 2)
  have hC₀ : 1 ≤ C₀ := hCm.trans (le_max_left _ _)
  have hε₀ : 0 < ε₀ := lt_min hεm hεb
  have hc : 0 ≤ c := hcm.trans (le_max_left _ _)
  have hM : 1 ≤ M := le_max_left _ _
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨C₀, ε₀, c, M, γ, hC₀, hε₀, hc, hM, hγ, ?_⟩
  intro W s hW hs x₀ hx₀ hWx hsx hηx hlate
  dsimp only
  let Z₀ := ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖
  let r := radius m C₀ ε₀ c W s Z₀
  have hZ₀ : 0 < Z₀ := hη.trans_le hηx
  have hr : 0 < r := by dsimp [r, radius]; positivity
  have hrm : r ≤ radius m Cm εm cm W s Z₀ := by
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact mul_le_mul (min_le_left _ _) (Real.exp_le_exp.mpr
        (by have := le_max_left cm (max cb ce); nlinarith)) (Real.exp_pos _).le hεm.le
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) _) (by positivity)
  have hrb : r ≤ εb / ((Cb * W) ^ (m + 1) * (1 + Z₀)) := by
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · have hexp : Real.exp (-(c * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc ε₀ * Real.exp (-(c * s)) ≤ ε₀ := by nlinarith
        _ ≤ εb := min_le_right _ _
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) _) (by positivity)
  obtain ⟨hAnal, hDiag, -⟩ := hb W s hW hs x₀ hx₀ hWx hsx hηx hlate
  have hAnalr := hAnal.mono (Metric.ball_subset_ball hrb)
  obtain ⟨δ, hδ0, hδZ, hδπ, hmotion⟩ := hmot W s hW hs x₀ hx₀ hWx hsx hηx
  have hmo : ∀ x ∈ Metric.ball x₀ r,
      complexOrdinaryPart x ∈ Y₂.ordinaryDomain ∧
      stableBoundedPointAt Y₂ (complexOrdinaryPart x) ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) ∧
      ‖stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖ ≤ 3 / 8 ∧
      (∀ l : Fin m, j.val ≤ l.val → |(flagScales (stableBaseExtension D) x l).re| ≤ s + 1) ∧
      ‖flagScales (stableBaseExtension D) x (stableLeadNode A) -
        flagScales (stableBaseExtension D) x₀ (stableLeadNode A)‖ ≤ δ := by
    intro x hx
    apply hmotion
    exact lt_of_lt_of_le (by rwa [Metric.mem_ball, dist_eq_norm] at hx) hrm
  let Zi : ComplexSpace (n + k) → ℂ := fun x => flagScales (stableBaseExtension D) x (stableLeadNode A)
  let ext : ℕ → ComplexSpace (n + k) → ℂ := fun d => (stablePresentation X C word Y₂ κ d).extract j.val j.isLt.le α
  have hZa : AnalyticOnNhd ℂ Zi (Metric.ball x₀ r) := fun x hx =>
    analyticOnNhd_flagScales (stableBaseExtension D) _ x (hmo x hx).1.1.1.1
  have h2exp : stableExponent A (2 : Fin (m + 3)) = F.coefficient (stableLeadNode A) := by
    simp [stableExponent, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]
  have hnot2 : ¬ (stablePresentation X C word Y₂ 0 0).Early j.val (2 : Fin (m + 3)) := by
    change ¬ flagFirstIndex (stableExponent A (2 : Fin (m + 3))) < j.val
    rw [h2exp]
    exact not_lt.mpr hσ
  have hE : ∀ x ∈ Metric.ball x₀ r, ∀ d : ℕ, ‖ext d x‖ ≤
      (Ct0 * Real.exp (ce * (s + 2))) *
        ((1 + (d : ℝ)) ^ Nn * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / (115 / 96 * A₀ * Z₀)) ^ d) := by
    intro x hx d
    obtain ⟨hxY, hbox, hθ, hre, hδx⟩ := hmo x hx
    have hZxl : 23 / 24 * Z₀ ≤ ‖Zi x‖ := by
      have hn := norm_sub_norm_le (Zi x₀) (Zi x)
      rw [norm_sub_rev (Zi x₀) (Zi x)] at hn
      change ‖Zi x - Zi x₀‖ ≤ δ at hδx
      change ‖Zi x₀‖ - ‖Zi x‖ ≤ ‖Zi x - Zi x₀‖ at hn
      have hnorm : ‖Zi x₀‖ = Z₀ := rfl
      rw [hnorm] at hn
      linarith
    have hy2 : ((stablePresentation X C word Y₂ 0 0).pointAt j.val x).1 (2 : Fin (m + 3)) =
        1 / ((A₀ : ℂ) * Zi x) := by
      simp only [FlagPresentation.pointAt, if_neg hnot2]
      exact stableArgument_two_eq X C word Y₂ x
    have hρb : ‖((stablePresentation X C word Y₂ 0 0).pointAt j.val x).1 (2 : Fin (m + 3))‖ /
        ‖1 + stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖ ≤ 2 / (115 / 96 * A₀ * Z₀) := by
      rw [hy2, norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA₀.le]
      have h1 : 5 / 8 ≤ ‖1 + stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖ := by
        have hn := norm_sub_norm_le (1 : ℂ) (-(stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)))
        rw [sub_neg_eq_add, norm_one, norm_neg] at hn
        linarith
      have hZi_pos : 0 < ‖Zi x‖ := by linarith
      have hden : 0 < A₀ * ‖Zi x‖ * ‖1 + stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖ :=
        mul_pos (mul_pos hA₀ hZi_pos) (by linarith)
      rw [div_div, div_le_div_iff₀ hden (by positivity)]
      have hprod := mul_le_mul hZxl h1 (by norm_num : (0 : ℝ) ≤ 5 / 8) (norm_nonneg (Zi x))
      nlinarith [mul_le_mul_of_nonneg_left hprod hA₀.le]
    simpa only [add_assoc, one_add_one_eq_two] using
      hext (s + 1) (115 / 96 * A₀ * Z₀) (by linarith) (by positivity) x hxY hbox hθ hre hρb d
  let Ser : ComplexSpace (n + k) × ComplexSpace (n + k) → ℂ := fun pt =>
    ∑' d : ℕ, analyticStepC ((p : ℂ) * ((A₀ : ℂ) * (Zi pt.1 * star (Zi (star pt.2))) ^ (1 / 2 : ℂ)) - d) * ext d pt.1
  have hpol : ∀ pt, stablePolarizedPrefix X C word A j.val j.isLt.le α pt = Ser pt := fun _ => rfl
  have hline : ∀ pt ∈ Metric.ball (x₀, star x₀) (r / 2), ∀ e : ComplexSpace (n + k), ‖e‖ ≤ 1 →
      ‖deriv (fun t : ℂ => Ser (pt.1, pt.2 + t • e)) 0‖ ≤
        500 * (Ct0 * Real.exp (ce * (s + 2))) * Sθ * (3 * p * A₀ * Z₀ / r) *
          Real.exp (-(cθ * (p * A₀ * Z₀ / 2))) := by
    intro pt hpt e he
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hpt
    have hstar : ‖star pt.2 - x₀‖ < r / 2 := by
      have h : star pt.2 - x₀ = star (pt.2 - star x₀) := by rw [star_sub, star_star]
      rw [h, norm_star]; exact hpt.2
    exact (analyticKernel% IndepDeriv.line_series_deriv_bound) Nn hGg hp hA₀ hη hcθ (by positivity) htail hr hZ₀ hZa rfl hδ0 hδZ
      (fun x hx => (hmo x hx).2.2.2.2) hδπ hηx
      (by rw [Metric.mem_ball, dist_eq_norm]; linarith [hpt.1]) hstar he ext hE
  have hfd := (analyticKernel% IndepDeriv.fderiv_bound_of_line) (hAnalr.mono (Metric.ball_subset_ball (by linarith)))
    (fun pt _ => hpol pt) hline
  refine ⟨hAnalr, (fun x hx => hDiag x (Metric.ball_subset_ball hrb hx)), ?_⟩
  intro pt hpt e he
  refine (hfd pt hpt e he).trans ?_
  have hce_c : ce ≤ c := (le_max_right cb ce).trans (le_max_right cm _)
  have hexp : Real.exp (ce * s) ≤ Real.exp (c * s) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hce_c hs)
  have hM0 : 0 ≤ 500 * Ct0 * Real.exp (2 * ce) * max Sθ 0 * (3 * p * A₀) := by positivity
  have hS : Sθ ≤ max Sθ 0 := le_max_left _ _
  have hdec : Real.exp (-(cθ * (p * A₀ * Z₀ / 2))) = Real.exp (-(γ * Z₀)) := by congr 1; dsimp [γ]; ring
  rw [hdec, show ce * (s + 2) = 2 * ce + ce * s by ring, Real.exp_add]
  have hmain : 500 * (Ct0 * (Real.exp (2 * ce) * Real.exp (ce * s))) * Sθ * (3 * p * A₀ * Z₀ / r) ≤
      M * Real.exp (c * s) * ((1 + Z₀) / r) := by
    calc _ ≤ (500 * Ct0 * Real.exp (2 * ce) * max Sθ 0 * (3 * p * A₀)) * Real.exp (ce * s) * (Z₀ / r) := by
            have hpos : 0 ≤ 500 * (Ct0 * (Real.exp (2 * ce) * Real.exp (ce * s))) * (3 * p * A₀ * Z₀ / r) := by positivity
            convert mul_le_mul_of_nonneg_left hS hpos using 1 <;> ring
      _ ≤ M * Real.exp (c * s) * ((1 + Z₀) / r) := by
            gcongr
            · exact le_max_right _ _
            · linarith
  exact mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le

end Hilbert16.OneRateLayers.StableWeightedDefect
