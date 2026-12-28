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
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.BoxNear
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LatePointMotion
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LeadScaleMotionRel
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ProportionPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableJetGevreyWide
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ThetaMotion
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.Extraction
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # Small neighborhoods of stable prefix points -/

noncomputable section

namespace Hilbert16.OneRateLayers.StableWeightedDefect

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S}

abbrev wideData (A : PrimitiveFlagMap (.stable S C) D) :=
  (stableBaseChartData A).restrict (2 * stableChartRadius A)
    (mul_pos two_pos (stableChartRadius_pos A))

/-- An exponentially small radius preserves the enlarged ordinary and small-argument
margins and keeps the leading scale within a fixed relative distance. -/
theorem motion (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (j : Fin m)
    (hσ : j.val ≤ stableInverseIndex A) (κ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ ε₀ c₁ : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ c₁ ∧
      ∀ W s : ℝ, 1 ≤ W → 0 ≤ s → ∀ x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val,
        (∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ W) →
        (∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| ≤ s) →
        η ≤ ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ →
        let Z₀ := ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖
        let r := ε₀ * Real.exp (-(c₁ * s)) / ((C₀ * W) ^ (m + 1) * (1 + Z₀))
        ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ Z₀ / 24 ∧
          3 * stableProportion X C word κ * stableLeadCoeff A * δ ≤ Real.pi / 4 ∧
          ∀ x, ‖x - x₀‖ < r →
            complexOrdinaryPart x ∈ (wideData A).ordinaryDomain ∧
            stableBoundedPointAt (wideData A) (complexOrdinaryPart x) ∈
              stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) ∧
            ‖stableTheta (wideData A) ((stablePresentation X C word (wideData A) 0 0).pointAt j.val x)‖ ≤ 3 / 8 ∧
            (∀ l : Fin m, j.val ≤ l.val → |(flagScales (stableBaseExtension D) x l).re| ≤ s + 1) ∧
            ‖flagScales (stableBaseExtension D) x (stableLeadNode A) -
              flagScales (stableBaseExtension D) x₀ (stableLeadNode A)‖ ≤ δ := by
  classical
  have hρ := stableChartRadius_pos A
  let Yb := stableBaseChartData A
  let Y₂ := wideData A
  have h2ρ : 0 < 2 * stableChartRadius A := by positivity
  have hball : Metric.ball (complexify b) (2 * (2 * stableChartRadius A)) ⊆ Yb.ordinaryDomain := by
    simpa [Yb, show 2 * (2 * stableChartRadius A) = 4 * stableChartRadius A by ring]
      using ball_stableChartRadius A
  obtain ⟨K₀, hK₀⟩ := StableChartData.exists_restrict_clock_bound Yb h2ρ hball
  obtain ⟨K₁, hK₁⟩ := exists_stableFactor_restrict_bound Yb h2ρ hball
  obtain ⟨C₀, hC₀, hmot⟩ := stableLatePoint_motion A
  obtain ⟨c₁, κ₁, hc₁, hκ₁, hθ⟩ := stableTheta_pointAt_motion X C word Y₂ j.val (max 1 K₁) K₀
  obtain ⟨C₁, hC₁, hlead⟩ := stableLeadScale_motion_rel A (stableBaseExtension D) j.val hσ
  let p := stableProportion X C word κ
  have hp : 0 < p := (stableProportion_pos X C word κ).1
  have hA₀ := stableLeadCoeff_pos A
  let μ := min B.inputRadius (min B.inputRadius B.parameterRadius) / 2
  have hμ : 0 < μ := by dsimp [μ]; exact div_pos (lt_min B.input_positive (lt_min B.input_positive B.parameter_positive)) two_pos
  let ε₀ := min 1 (min μ (min (1 / κ₁) (min (1 / (24 * C₁)) (Real.pi / (12 * p * stableLeadCoeff A * C₁)))))
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀μ : ε₀ ≤ μ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀κ : ε₀ ≤ 1 / κ₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀C : ε₀ ≤ 1 / (24 * C₁) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₀π : ε₀ ≤ Real.pi / (12 * p * stableLeadCoeff A * C₁) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨C₀, ε₀, c₁, hC₀, hε₀, hc₁, ?_⟩
  intro W s hW hs x₀ hx₀ hWx hsx hηx
  dsimp only
  let Z₀ := ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖
  have hZ₀ : 0 < Z₀ := hη.trans_le hηx
  let ε := ε₀ * Real.exp (-(c₁ * s)) / (1 + Z₀)
  have hεpos : 0 < ε := by dsimp [ε]; positivity
  have hexp : Real.exp (-(c₁ * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hεle : ε ≤ ε₀ := by
    dsimp [ε]
    calc ε₀ * Real.exp (-(c₁ * s)) / (1 + Z₀) ≤ ε₀ * Real.exp (-(c₁ * s)) :=
        div_le_self (by positivity) (by linarith)
      _ ≤ ε₀ := by nlinarith
  have hε1 : ε ≤ 1 := hεle.trans hε₀1
  have hεκ : ε * κ₁ * Real.exp (c₁ * s) ≤ 1 := by
    have heq : ε * κ₁ * Real.exp (c₁ * s) = ε₀ * κ₁ / (1 + Z₀) := by
      dsimp [ε]
      calc _ = (ε₀ * κ₁ / (1 + Z₀)) * (Real.exp (-(c₁ * s)) * Real.exp (c₁ * s)) := by ring
        _ = ε₀ * κ₁ / (1 + Z₀) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [heq]
    have hκ : ε₀ * κ₁ ≤ 1 := (le_div_iff₀ hκ₁).mp hε₀κ
    exact (div_le_self (by positivity) (by linarith)).trans hκ
  have hεC : ε * C₁ ≤ 1 / 24 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 24 * C₁)).mp hε₀C
    nlinarith [mul_le_mul_of_nonneg_right hεle hC₁.le]
  let δ := C₁ * ε * Z₀
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hδZ : δ ≤ Z₀ / 24 := by dsimp [δ]; nlinarith [mul_le_mul_of_nonneg_right hεC hZ₀.le]
  have hδε : δ ≤ C₁ * ε₀ := by
    have he : ε * Z₀ ≤ ε₀ := by
      dsimp [ε]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by linarith : 0 < 1 + Z₀)).mpr
      have h1 := mul_le_mul_of_nonneg_right hexp hZ₀.le
      nlinarith
    dsimp [δ]
    nlinarith [mul_le_mul_of_nonneg_left he hC₁.le]
  refine ⟨δ, hδ0, hδZ, ?_, ?_⟩
  · have hπ := (le_div_iff₀ (by positivity : 0 < 12 * p * stableLeadCoeff A * C₁)).mp hε₀π
    change 3 * p * stableLeadCoeff A * δ ≤ Real.pi / 4
    nlinarith [mul_le_mul_of_nonneg_left hδε (show 0 ≤ 3 * p * stableLeadCoeff A by positivity)]
  intro x hd
  have hr : ε₀ * Real.exp (-(c₁ * s)) / ((C₀ * W) ^ (m + 1) * (1 + Z₀)) =
      ε / (C₀ * W) ^ (m + 1) := by dsimp [ε]; rw [div_div]; congr 1; ring
  rw [hr] at hd
  have hx₀ord : complexOrdinaryPart x₀ ∈ Yb.ordinaryDomain ∩ Metric.ball (complexify b) (stableChartRadius A) :=
    StableChartData.restrict_ordinaryDomain Yb _ hρ hx₀.1.1
  have hx₀Y : complexOrdinaryPart x₀ ∈ Y₂.ordinaryDomain :=
    StableChartData.mem_restrict_ordinaryDomain Yb _ h2ρ hx₀ord.1
      (Metric.ball_subset_ball (by linarith) hx₀ord.2)
  obtain ⟨hxo, hxb, hbpt, hbg, hclk, hsc, hfac⟩ := hmot j W ε hW hεpos hε1 x₀ x hx₀ord.2 hWx hd
  have hxY : complexOrdinaryPart x ∈ Y₂.ordinaryDomain :=
    StableChartData.mem_restrict_ordinaryDomain Yb _ h2ρ hxo hxb
  have hbox : stableBoundedPointAt Y₂ (complexOrdinaryPart x) ∈
      stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) := by
    apply mem_stableBoundedBox_of_near hx₀.2
    exact hbpt.trans (hεle.trans hε₀μ)
  have hθx := hθ s ε x₀ x hs hεpos.le (fun l hl => hsx l (Fin.le_def.mpr hl))
    (fun l hl => hsc l (Fin.le_def.mpr hl))
    (fun t => (hK₁ _ hxY t).trans (le_max_right _ _)) hfac (hK₀ _ hx₀Y) hclk hεκ
  have hθ0 : ‖stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x₀)‖ < 1 / 4 := hx₀.1.2.2.2
  have hθ38 : ‖stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖ ≤ 3 / 8 := by
    have hn := norm_sub_norm_le (stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x))
      (stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x₀))
    linarith
  refine ⟨hxY, hbox, hθ38, ?_, hlead ε x₀ x hεpos.le (by linarith) hbg
    (fun l hl => hsc l (Fin.le_def.mpr hl))⟩
  intro l hl
  have h0 := hsx l (Fin.le_def.mpr hl)
  change |(flagScales (stableBaseExtension D) x₀ l).re| ≤ s at h0
  have h1 := (Complex.abs_re_le_norm _).trans (hsc l (Fin.le_def.mpr hl))
  rw [Complex.sub_re] at h1
  have h2 := abs_sub_abs_le_abs_sub (flagScales (stableBaseExtension D) x l).re
    (flagScales (stableBaseExtension D) x₀ l).re
  linarith

end Hilbert16.OneRateLayers.StableWeightedDefect
