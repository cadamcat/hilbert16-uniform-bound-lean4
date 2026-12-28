import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.LayerExtractDomain
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Small later arguments put a point in the stable extraction domain

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

private theorem bound_theta_ratio_clock (S₀ : ℝ) (hS₀ : 0 ≤ S₀) :
    S₀ * (1 / (4 * (1 + S₀))) < 1 / 4 := by
  have hden4 : 0 < 4 * (1 + S₀) := by linarith
  rw [mul_one_div, div_lt_iff₀ hden4]
  linarith

/- Proof sketch. Unfold `FlagPresentation.extractDomain`, `stablePresentation`, `stableRoom`, `FlagPresentation.pointAt`. Ordinary part: `hord.1`. Bounded point: `hord.2` and the library box lies in the doubled box (`‖·‖ < r ≤ 2 r`). `Θ` at the evaluation point is `∑ l, ρ_l y_(3+l) + o y_2` (`stableTheta`, 07-regular.tex:436–445) with each `y_t` either `0` (early) or the actual argument, of norm `≤ δ := 1 / (4 * (1 + ∑ |ρ_l| + K₀))` by `hsmall`; so `‖Θ‖ ≤ (∑ |ρ_l| + K₀) δ < 1/4` (`norm_add_le`, `norm_sum_le`, `hK₀`). The previous proof below is this argument with `K₀ / A₀` in place of `K₀`. -/
/-- A point whose ordinary part lies in the stable box room, with bounded clock remainder, and whose non-extracted small arguments are small, lies in the extraction domain of the stable presentation at that band. -/
theorem stablePresentation_mem_extractDomain (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (j : ℕ)
    {K₀ : ℝ} {x : ComplexSpace (n + k)} (hord : complexOrdinaryPart x ∈ stableBoxRoom B Y)
    (hK₀ : ‖Y.clock.value (complexOrdinaryPart x)‖ ≤ K₀)
    (hsmall : ∀ t, ¬ (stablePresentation X C word Y 0 0).Early j t →
      ‖(stablePresentation X C word Y 0 0).argument t x‖ ≤
        1 / (4 * (1 + ∑ l, |stableRatioCoeff A l| + K₀))) :
    x ∈ (stablePresentation X C word Y 0 0).extractDomain j := by
  obtain ⟨hord1, hord2⟩ := hord
  obtain ⟨hb1, hb2⟩ := hord2
  have hmargin : 0 ≤ stableBoxMargin B A := le_max_left 0 _
  have hpt : ((stablePresentation X C word Y 0 0).pointAt j x).2 = complexOrdinaryPart x := rfl
  have hbox : stableBoundedPointAt Y ((stablePresentation X C word Y 0 0).pointAt j x).2 ∈
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) := by
    rw [hpt]
    exact ⟨by linarith [hb1, hmargin, B.input_positive],
      by linarith [hb2, hmargin, B.parameter_positive]⟩
  have hK₀_nonneg : 0 ≤ K₀ := (norm_nonneg _).trans hK₀
  have hsum_nonneg : 0 ≤ ∑ l : Fin m, |stableRatioCoeff A l| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  generalize hδ : 1 / (4 * (1 + ∑ l, |stableRatioCoeff A l| + K₀)) = δ at hsmall
  have hδ_nonneg : 0 ≤ δ := by
    rw [← hδ]
    apply div_nonneg zero_le_one
    linarith
  have hy_le : ∀ t : Fin (m + 3),
      ‖((stablePresentation X C word Y 0 0).pointAt j x).1 t‖ ≤ δ := by
    intro t
    dsimp only [FlagPresentation.pointAt]
    split_ifs with ht
    · rw [norm_zero]
      exact hδ_nonneg
    · exact hsmall t ht
  have hsum_le : ‖∑ l : Fin m, (stableRatioCoeff A l : ℂ) *
      ((stablePresentation X C word Y 0 0).pointAt j x).1 (stableRatioIndex l)‖ ≤
      (∑ l : Fin m, |stableRatioCoeff A l|) * δ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hy_le _) (abs_nonneg _)
  have hrem_le : ‖Y.clock.value ((stablePresentation X C word Y 0 0).pointAt j x).2 *
      ((stablePresentation X C word Y 0 0).pointAt j x).1 (2 : Fin (m + 3))‖ ≤ K₀ * δ := by
    rw [hpt, norm_mul]
    exact mul_le_mul hK₀ (hy_le 2) (norm_nonneg _) hK₀_nonneg
  have hθ_bound : ‖stableTheta Y ((stablePresentation X C word Y 0 0).pointAt j x)‖ ≤
      ((∑ l : Fin m, |stableRatioCoeff A l|) + K₀) * δ := by
    unfold stableTheta
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add hsum_le hrem_le)
  have hS_eq : 1 + ∑ l, |stableRatioCoeff A l| + K₀ =
      1 + ((∑ l : Fin m, |stableRatioCoeff A l|) + K₀) := by ring
  have hS₀ : 0 ≤ (∑ l : Fin m, |stableRatioCoeff A l|) + K₀ :=
    add_nonneg hsum_nonneg hK₀_nonneg
  have hθ_lt : ‖stableTheta Y ((stablePresentation X C word Y 0 0).pointAt j x)‖ < 1 / 4 := by
    refine lt_of_le_of_lt hθ_bound ?_
    rw [← hδ, hS_eq]
    exact bound_theta_ratio_clock _ hS₀
  exact ⟨hord1, hord1, hbox, hθ_lt⟩

end Hilbert16.OneRateLayers
