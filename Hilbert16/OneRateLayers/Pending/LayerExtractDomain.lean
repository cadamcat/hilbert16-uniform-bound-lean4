import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
/-!
# Small later arguments put a point in the layer extraction domain
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

private theorem bound_theta_ratio_clock (S₀ : ℝ) (hS₀ : 0 ≤ S₀) :
    S₀ * (1 / (4 * (1 + S₀))) < 1 / 4 := by
  have hden4 : 0 < 4 * (1 + S₀) := by linarith
  rw [mul_one_div, div_lt_iff₀ hden4]
  linarith

/- Proof sketch. Unfold `FlagPresentation.extractDomain`, `layerPresentation`, `layerRoom`, `FlagPresentation.pointAt`. Ordinary part: `hord.1`. Bounded point: `hord.2` and the library box lies in the doubled box (`‖·‖ < r ≤ 2 r`). `Θ` at the evaluation point is `∑ l, ρ_l y_(3+l) + o y_2` (`layerTheta`, 07-regular.tex:436–445) with each `y_t` either `0` (early) or the actual argument, of norm `≤ δ := 1 / (4 * (1 + ∑ |ρ_l| + K₀))` by `hsmall`; so `‖Θ‖ ≤ (∑ |ρ_l| + K₀) δ < 1/4` (`norm_add_le`, `norm_sum_le`, `hK₀`, `bound_theta_ratio_clock`). The previous proof below is this argument with `K₀ / A₀` in place of `K₀`. -/
/-- A point whose ordinary part lies in the layer box room, with bounded clock remainder, and whose non-extracted small arguments are small, lies in the extraction domain of the layer presentation at that band. -/
theorem layerPresentation_mem_extractDomain (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (j : ℕ)
    {K₀ : ℝ} {x : ComplexSpace (n + k)} (hord : complexOrdinaryPart x ∈ layerBoxRoom B Y)
    (hK₀ : ‖Y.clock.value (complexOrdinaryPart x)‖ ≤ K₀)
    (hsmall : ∀ t, ¬ (layerPresentation X C word Y 0 0).Early j t →
      ‖(layerPresentation X C word Y 0 0).argument t x‖ ≤
        1 / (4 * (1 + ∑ l, |layerRatioCoeff A l| + K₀))) :
    x ∈ (layerPresentation X C word Y 0 0).extractDomain j := by
  obtain ⟨hord1, hord2⟩ := hord
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hord2
  have hmargin : 0 ≤ layerBoxMargin B A := le_max_left 0 _
  have hpt : ((layerPresentation X C word Y 0 0).pointAt j x).2 = complexOrdinaryPart x := rfl
  have hbox : layerBoundedPointAt Y ((layerPresentation X C word Y 0 0).pointAt j x).2 ∈
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) := by
    rw [hpt]
    exact ⟨by linarith [hb1, hmargin, B.amplitude_positive],
      by linarith [hb2, hmargin, B.amplitude_positive],
      by linarith [hb3, hmargin, B.input_positive],
      by linarith [hb4, hmargin, B.parameter_positive]⟩
  set y := (layerPresentation X C word Y 0 0).pointAt j x
  let δ : ℝ := 1 / (4 * (1 + ∑ l, |layerRatioCoeff A l| + K₀))
  let S₀ : ℝ := (∑ l : Fin m, |layerRatioCoeff A l|) + K₀
  have hK₀_nonneg : 0 ≤ K₀ := (norm_nonneg _).trans hK₀
  have hsum_nonneg : 0 ≤ ∑ l : Fin m, |layerRatioCoeff A l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS₀ : 0 ≤ S₀ := add_nonneg hsum_nonneg hK₀_nonneg
  have hden : 0 < 1 + ∑ l, |layerRatioCoeff A l| + K₀ := by linarith
  have hden4 : 0 < 4 * (1 + ∑ l, |layerRatioCoeff A l| + K₀) := by linarith
  have hδ_pos : 0 < δ := one_div_pos.mpr hden4
  have hy_le : ∀ t : Fin (m + 3), ‖y.1 t‖ ≤ δ := by
    intro t
    dsimp [y, FlagPresentation.pointAt]
    split_ifs with ht
    · rw [norm_zero]
      exact hδ_pos.le
    · exact hsmall t ht
  have hcount : 2 < (layerPresentation X C word Y 0 0).count := by
    show 2 < m + 3
    omega
  have hθ_norm : ‖layerTheta Y y‖ ≤
      ‖∑ l : Fin m, (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l)‖ +
      ‖(Y.clock.value y.2) * y.1 ⟨2, hcount⟩‖ := by
    dsimp [layerTheta]
    exact norm_add_le _ _
  have hsum_le : ‖∑ l : Fin m, (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l)‖ ≤
      (∑ l : Fin m, |layerRatioCoeff A l|) * δ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hy_le _) (abs_nonneg _)
  have hclock : ‖Y.clock.value y.2‖ ≤ K₀ := by
    rw [hpt]
    exact hK₀
  have hrem_le : ‖(Y.clock.value y.2) * y.1 ⟨2, hcount⟩‖ ≤ K₀ * δ := by
    rw [norm_mul]
    exact mul_le_mul hclock (hy_le ⟨2, hcount⟩) (norm_nonneg _) hK₀_nonneg
  have hθ_bound : ‖layerTheta Y y‖ ≤ S₀ * δ := by
    refine hθ_norm.trans ?_
    dsimp [S₀]
    rw [add_mul]
    exact add_le_add hsum_le hrem_le
  have hS₀_assoc : 1 + ∑ l, |layerRatioCoeff A l| + K₀ = 1 + S₀ := by
    dsimp [S₀]
    ring
  have hδ_eq : δ = 1 / (4 * (1 + S₀)) := by
    dsimp [δ]
    rw [hS₀_assoc]
  have hθ_lt : ‖layerTheta Y y‖ < 1 / 4 := by
    refine lt_of_le_of_lt hθ_bound ?_
    rw [hδ_eq]
    exact bound_theta_ratio_clock S₀ hS₀
  refine ⟨hord1, ⟨by rw [hpt]; exact hord1, hbox, hθ_lt⟩⟩

end Hilbert16.OneRateLayers
