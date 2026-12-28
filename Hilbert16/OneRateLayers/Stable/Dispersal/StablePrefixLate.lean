import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPrefixLate
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.ShiftBound
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.BoxNear
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LatePointMotion
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LatePrefixFinite
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableTaylorBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableValueWide
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ThetaMotion
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WideRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Prefix functions after the inverse leading clock on small balls

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.

After the first index `σ(i)` of `h₀` every truncation weight of the stable
dispersal is one and only finitely many inverse-clock degrees enter, so the
prefix function is a finite sum of first-index Taylor coefficients of the stable
value at the evaluation point times shift powers. On a complex ball of radius
`exp (-C s) (C₀ W)^{-(m+1)}` about a point of the prefix domain, where the scales
from node `j` on are bounded by `W` and their real parts by `s`, it is
holomorphic and bounded by `M exp (C s)`: the clock correction `Θ` moves by at
most `1/8`, so the Taylor coefficients stay bounded (Cauchy estimates in the
early arguments on the wide room `|Θ| < 1/2`), and each shift power has
modulus at most `exp (|ν|₁ (s + 1))`.

Source: `07-regular.tex:459–509,528–557`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

/-- After the leading node and the first index of `h₀`, the prefix function of a
label is holomorphic and bounded by `M exp (c s)` on complex balls of radius
`ε₀ exp (-c s) (C₀ W)^{-(m+1)}` about every point of the prefix domain whose
scales from node `j` on are bounded by `W ≥ 1` and have real parts of modulus at
most `s`. Source: `07-regular.tex:459–509,528–557`. -/
theorem stablePrefixLate_ball (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (j : Fin m) (α : Space j.val)
    (hl : (stableLeadNode A).val < j.val) (hσ : stableInverseIndex A < j.val) :
    ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val,
        (∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ W) →
        (∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)
          (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
          ‖stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α x‖ ≤ M * Real.exp (c * s) := by
  classical
  have hρ : 0 < stableChartRadius A := stableChartRadius_pos A
  have h2ρ : 0 < 2 * stableChartRadius A := by positivity
  set Yb := stableBaseChartData A with hYb
  set Y₂ := Yb.restrict (2 * stableChartRadius A) h2ρ with hY₂
  have hj : j.val ≤ m := j.isLt.le
  set κ := stableCharge A α with hκ
  have hball : Metric.ball (complexify b) (2 * (2 * stableChartRadius A)) ⊆ Yb.ordinaryDomain := by
    have h := ball_stableChartRadius A
    rwa [show 2 * (2 * stableChartRadius A) = 4 * stableChartRadius A by ring]
  obtain ⟨K₀, hK₀⟩ := StableChartData.exists_restrict_clock_bound Yb h2ρ hball
  obtain ⟨K₁, hK₁⟩ := exists_stableFactor_restrict_bound Yb h2ρ hball
  obtain ⟨C₀, hC₀, hmot⟩ := stableLatePoint_motion A
  obtain ⟨c₁, κ₁, hc₁, hκ₁, hθ⟩ := stableTheta_pointAt_motion X C word Y₂ j.val (max 1 K₁) K₀
  obtain ⟨Dd, hDd⟩ := stablePrefixValue_late_eq_sum X C word Y₂ j.val hj α hσ
  have hfin := (stablePresentation X C word Y₂ 0 0).matches_finite j.val hj α
  choose Mb hMb using fun (d : ℕ) (β : Fin (m + 3) → ℕ) =>
    stableValue_smallTaylorCoeff_bound X C word Y₂ κ d j.val hl hσ β hK₀
  -- constants
  set nν : Fin (m + 3) → ℝ := fun t => ∑ l, |stableExponent A t l| with hnν
  have hnν0 : ∀ t, 0 ≤ nν t := fun t => Finset.sum_nonneg fun l _ => abs_nonneg _
  set cβ : (Fin (m + 3) → ℕ) → ℝ := fun β => ∑ t, (β t : ℝ) * nν t with hcβ
  have hcβ0 : ∀ β, 0 ≤ cβ β := fun β => Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (hnν0 t)
  set c := c₁ + ∑ β ∈ hfin.toFinset, cβ β with hc
  have hc0 : 0 ≤ c := add_nonneg hc₁ (Finset.sum_nonneg fun β _ => hcβ0 β)
  have hc₁c : c₁ ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg fun β _ => hcβ0 β)
  have hcβc : ∀ β ∈ hfin.toFinset, cβ β ≤ c := fun β hβ =>
    (Finset.single_le_sum (fun β _ => hcβ0 β) hβ).trans (le_add_of_nonneg_left hc₁)
  set K₁' := max 1 K₁ with hK₁'
  have hK₁'1 : 1 ≤ K₁' := le_max_left _ _
  set M := ∑ d ∈ Finset.range (Dd + 1), ∑ β ∈ hfin.toFinset,
    |Mb d β| * K₁' ^ (∑ t, β t) * Real.exp c with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun β _ => by positivity
  set μ := min B.inputRadius (min B.inputRadius B.parameterRadius) / 2 with hμ
  have hμ0 : 0 < μ := by
    have := B.input_positive; have := B.parameter_positive
    simp only [hμ]; positivity
  set ε₀ := min 1 (min μ (1 / κ₁)) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min one_pos (lt_min hμ0 (by positivity))
  have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀μ : ε₀ ≤ μ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀κ : ε₀ * κ₁ ≤ 1 := by
    have h' : ε₀ ≤ 1 / κ₁ := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hκ₁] at h'
    linarith
  refine ⟨C₀, ε₀, M, c, hC₀, hε₀0, hM0, hc0, ?_⟩
  intro W s hW hs x₀ hx₀ hWx hsx
  set ε := ε₀ * Real.exp (-(c * s)) with hε
  have hεpos : 0 < ε := by positivity
  have hexp1 : Real.exp (-(c * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hεε₀ : ε ≤ ε₀ := by
    calc ε = ε₀ * Real.exp (-(c * s)) := rfl
      _ ≤ ε₀ * 1 := mul_le_mul_of_nonneg_left hexp1 hε₀0.le
      _ = ε₀ := mul_one _
  have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
  have hεκ : ε * κ₁ * Real.exp (c₁ * s) ≤ 1 := by
    have h1 : Real.exp (-(c * s)) * Real.exp (c₁ * s) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    calc ε * κ₁ * Real.exp (c₁ * s) = ε₀ * κ₁ * (Real.exp (-(c * s)) * Real.exp (c₁ * s)) := by
          rw [hε]; ring
      _ ≤ ε₀ * κ₁ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := by linarith
  -- facts at the center
  have hx₀ord : complexOrdinaryPart x₀ ∈ Yb.ordinaryDomain ∩
      Metric.ball (complexify b) (stableChartRadius A) :=
    StableChartData.restrict_ordinaryDomain Yb _ hρ hx₀.1.1
  have hx₀Y : complexOrdinaryPart x₀ ∈ Y₂.ordinaryDomain :=
    StableChartData.mem_restrict_ordinaryDomain Yb _ h2ρ hx₀ord.1
      (Metric.ball_subset_ball (by linarith) hx₀ord.2)
  have hx₀θ : ‖stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x₀)‖ < 1 / 4 :=
    hx₀.1.2.2.2
  have hx₀box : stableBoundedPointAt Yb (complexOrdinaryPart x₀) ∈
      stableBoundedBox S B.inputRadius B.parameterRadius := hx₀.2
  -- facts on the ball
  have hfacts : ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
      complexOrdinaryPart x ∈ Y₂.ordinaryDomain ∧
      stableBoundedPointAt Y₂ (complexOrdinaryPart x) ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) ∧
      ‖stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖ ≤ 3 / 8 ∧
      (∀ l : Fin m, j.val ≤ l.val → |(flagScales (stableBaseExtension D) x l).re| ≤ s + 1) ∧
      x ∈ stableWideDomain X C word Y₂ j.val := by
    intro x hx
    have hd : ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) := by
      rw [Metric.mem_ball, dist_eq_norm] at hx; exact hx
    obtain ⟨hxo, hxb, hbpt, -, hclk, hsc, hfac⟩ := hmot j W ε hW hεpos hε1 x₀ x hx₀ord.2 hWx hd
    have hxY : complexOrdinaryPart x ∈ Y₂.ordinaryDomain :=
      StableChartData.mem_restrict_ordinaryDomain Yb _ h2ρ hxo hxb
    have hbox : stableBoundedPointAt Y₂ (complexOrdinaryPart x) ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) :=
      mem_stableBoundedBox_of_near hx₀box (hbpt.trans (hεε₀.trans hε₀μ))
    have hθx := hθ s ε x₀ x hs hεpos.le
      (fun l hl => hsx l (Fin.le_iff_val_le_val.mpr hl))
      (fun l hl => hsc l (Fin.le_iff_val_le_val.mpr hl))
      (fun t => (hK₁ _ hxY t).trans (le_max_right _ _)) hfac (hK₀ _ hx₀Y) hclk hεκ
    have hθ38 : ‖stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖ ≤ 3 / 8 := by
      have := norm_sub_norm_le (stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x))
        (stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x₀))
      linarith
    refine ⟨hxY, hbox, hθ38, ?_, hxY, hxY,
      stableBoundedBox_mono (by linarith [B.input_positive])
        (by linarith [B.parameter_positive]) hbox, by linarith⟩
    intro l hl
    have h1 := hsx l (Fin.le_iff_val_le_val.mpr hl)
    have h2 := hsc l (Fin.le_iff_val_le_val.mpr hl)
    have h3 : |(flagScales (stableBaseExtension D) x l).re - (flagScales (stableBaseExtension D) x₀ l).re| ≤ ε := by
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans h2
    have h4 := abs_sub_abs_le_abs_sub (flagScales (stableBaseExtension D) x l).re
      (flagScales (stableBaseExtension D) x₀ l).re
    change |(flagScales (stableChartExtension A) x₀ l).re| ≤ s at h1
    have h5 : |(flagScales (stableBaseExtension D) x₀ l).re| ≤ s := h1
    linarith
  have hU : IsOpen (stableWideDomain X C word Y₂ j.val) :=
    (stableWidePresentation X C word Y₂ 0 0).isOpen_extractDomain j.val
  have hval : stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α =
      stablePrefixValue X C word Y₂ j.val hj α := rfl
  rw [hval]
  constructor
  · intro x hx
    have hxU := (hfacts x hx).2.2.2.2
    have hg : AnalyticAt ℂ (fun y => ∑ d ∈ Finset.range (Dd + 1),
        (stablePresentation X C word Y₂ κ d).extract j.val hj α y) x := by
      refine (Finset.analyticAt_sum (Finset.range (Dd + 1)) fun d _ =>
        (stableWidePresentation X C word Y₂ κ d).analyticOnNhd_extract j.val hj α x hxU).congr
          (Filter.Eventually.of_forall fun y => ?_)
      rw [Finset.sum_apply]; rfl
    exact hg.congr (Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy => (hDd y hy).symm)
  · intro x hx
    obtain ⟨hxY, hbox, hθ38, hre, hxU⟩ := hfacts x hx
    rw [hDd x hxU, hM, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [(stablePresentation X C word Y₂ κ d).extract_eq_sum j.val hj α hfin x, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β hβ => ?_)
    have hearly : ∀ t, (stablePresentation X C word Y₂ 0 0).Early j.val t →
        ((stablePresentation X C word Y₂ 0 0).pointAt j.val x).1 t = 0 := fun t ht => by
      simp only [FlagPresentation.pointAt, if_pos ht]
    have hcoef : ‖smallTaylorCoeff (stableValue X C word Y₂ κ d)
        ((stablePresentation X C word Y₂ 0 0).pointAt j.val x) β‖ ≤ |Mb d β| :=
      (hMb d β ((stablePresentation X C word Y₂ 0 0).pointAt j.val x) hxY hbox hearly hθ38).trans
        (le_abs_self _)
    have hpt : (stablePresentation X C word Y₂ κ d).pointAt j.val x =
        (stablePresentation X C word Y₂ 0 0).pointAt j.val x := rfl
    have hsh : ∀ t, ‖(stablePresentation X C word Y₂ κ d).shifted j.val t x‖ ≤
        Real.exp (nν t * (s + 1)) * K₁' := by
      intro t
      simp only [FlagPresentation.shifted, norm_mul]
      exact mul_le_mul (norm_flagShiftFrom_le _ j.val (stableExponent A t) x (by linarith) hre)
        ((hK₁ _ hxY t).trans (le_max_right _ _)) (norm_nonneg _) (Real.exp_pos _).le
    have hprod : ‖∏ t, (stablePresentation X C word Y₂ κ d).shifted j.val t x ^ β t‖ ≤
        Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := by
      rw [norm_prod]
      have hprodEq : ∏ t, (Real.exp (nν t * (s + 1)) * K₁') ^ β t =
          Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := by
        rw [Finset.prod_congr rfl (fun t _ => mul_pow (Real.exp (nν t * (s + 1))) K₁' (β t)),
          Finset.prod_mul_distrib]
        congr 1
        · rw [Finset.prod_congr rfl (fun t _ => (Real.exp_nat_mul (nν t * (s + 1)) (β t)).symm),
            ← Real.exp_sum]
          congr 1
          show ∑ t, (β t : ℝ) * (nν t * (s + 1)) = (∑ t, (β t : ℝ) * nν t) * (s + 1)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
        · exact Finset.prod_pow_eq_pow_sum _ _ _
      calc ∏ t, ‖(stablePresentation X C word Y₂ κ d).shifted j.val t x ^ β t‖
          ≤ ∏ t, (Real.exp (nν t * (s + 1)) * K₁') ^ β t := by
            refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) (fun t _ => ?_)
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hsh t) _
        _ = Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := hprodEq
    have hexpc : Real.exp (cβ β * (s + 1)) ≤ Real.exp c * Real.exp (c * s) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hcβc β hβ, hcβ0 β])
    rw [norm_mul, hpt]
    calc ‖smallTaylorCoeff (stablePresentation X C word Y₂ κ d).value
          ((stablePresentation X C word Y₂ 0 0).pointAt j.val x) β‖ *
          ‖∏ t, (stablePresentation X C word Y₂ κ d).shifted j.val t x ^ β t‖
        ≤ |Mb d β| * (Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t)) :=
          mul_le_mul hcoef hprod (norm_nonneg _) (abs_nonneg _)
      _ ≤ |Mb d β| * (Real.exp c * Real.exp (c * s) * K₁' ^ (∑ t, β t)) := by
          gcongr
      _ = |Mb d β| * K₁' ^ (∑ t, β t) * Real.exp c * Real.exp (c * s) := by ring

end Hilbert16.OneRateLayers
