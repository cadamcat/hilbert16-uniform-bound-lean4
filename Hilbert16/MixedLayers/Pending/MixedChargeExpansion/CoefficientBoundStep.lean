import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.CauchyBounds
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.CoefficientSlices
import Hilbert16.MixedLayers.RecipeDerivative
/-! # Cauchy estimates for a recipe coefficient derivative -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem norm_dir_x_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (w : X) :
    ‖(w, ((0 : ℂ), (0 : ℂ)))‖ ≤ ‖w‖ := by
  rw [Prod.norm_def]
  simp

/-- The direction `(0, 1, 0)` has norm at most one. -/
theorem norm_dir_L_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] :
    ‖((0 : X), ((1 : ℂ), (0 : ℂ)))‖ ≤ 1 := by
  rw [Prod.norm_def]
  simp

/-- The direction `(0, 0, 1)` has norm at most one. -/
theorem norm_dir_W_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] :
    ‖((0 : X), ((0 : ℂ), (1 : ℂ)))‖ ≤ 1 := by
  rw [Prod.norm_def]
  simp

theorem derivative_coefficient {S : MixedSpec} (v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (vL vW : ℝ) (R' : MixedComplexRecipe S) (p : ℕ) (z : MixedCoefficientPoint S × ℂ × ℂ)
    (hdiff : DifferentiableAt ℂ
      (fun w : MixedCoefficientPoint S × ℂ × ℂ => R'.coefficient (p / 11) w.1 w.2.1 w.2.2) z) :
    (MixedComplexRecipe.derivative v vL vW R').coefficient p z.1 z.2.1 z.2.2 =
      if p % 11 = 0 then
        fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ => R'.coefficient (p / 11) w.1 w.2.1 w.2.2) z
            (v.2, ((0 : ℂ), (0 : ℂ))) +
          v.1.1 * fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ => R'.coefficient (p / 11) w.1 w.2.1 w.2.2) z
            ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ))) +
          v.1.2 * fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ => R'.coefficient (p / 11) w.1 w.2.1 w.2.2) z
            ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ)))
      else mixedMonomialFactor (R'.monomial (p / 11)) vL vW (p % 11) *
        R'.coefficient (p / 11) z.1 z.2.1 z.2.2 := by
  obtain ⟨x, a, b⟩ := z
  have h1 : fderiv ℂ (fun y => R'.coefficient (p / 11) y a b) x v.2 =
      fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ => R'.coefficient (p / 11) w.1 w.2.1 w.2.2) (x, a, b)
        (v.2, ((0 : ℂ), (0 : ℂ))) :=
    fderiv_slice_fst hdiff v.2
  have h2 : deriv (fun s => R'.coefficient (p / 11) x s b) a =
      fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ => R'.coefficient (p / 11) w.1 w.2.1 w.2.2) (x, a, b)
        ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ))) :=
    deriv_slice_snd_fst hdiff
  have h3 : deriv (fun t => R'.coefficient (p / 11) x a t) b =
      fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ => R'.coefficient (p / 11) w.1 w.2.1 w.2.2) (x, a, b)
        ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ))) :=
    deriv_slice_snd_snd hdiff
  simp only [MixedComplexRecipe.derivative]
  split_ifs with hk
  · rw [h1, h2, h3]
  · rfl

theorem analyticOnNhd_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) {f g : E → ℂ} (hf : AnalyticOnNhd ℂ f U) (h : ∀ u ∈ U, f u = g u) :
    AnalyticOnNhd ℂ g U := by
  intro w hw
  exact (hf w hw).congr (Filter.eventually_of_mem (hU.mem_nhds hw) fun u hu => h u hu)

/-- The directional derivative of a holomorphic function is holomorphic, in every fixed direction. -/
theorem analyticOnNhd_fderiv_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {G : E → ℂ} (hG : AnalyticOnNhd ℂ G U) (d : E) :
    AnalyticOnNhd ℂ (fun u => fderiv ℂ G u d) U := by
  have hap : AnalyticOnNhd ℂ (ContinuousLinearMap.apply ℂ ℂ d) Set.univ :=
    (ContinuousLinearMap.apply ℂ ℂ d).analyticOnNhd _
  exact hap.comp hG.fderiv (fun _ _ => Set.mem_univ _)

/-- A combination of three directional derivatives, as produced by one derivative step of a jet, is
holomorphic on the ball and bounded by `2 M Λ / r` on the ball of half radius. -/
theorem jet_deriv_step {S : MixedSpec} (G : MixedCoefficientPoint S × ℂ × ℂ → ℂ)
    (z0 : MixedCoefficientPoint S × ℂ × ℂ) (r M Λ : ℝ) (hr : 0 < r) (hM0 : 0 ≤ M)
    (hG : AnalyticOnNhd ℂ G (Metric.ball z0 r)) (hbd : ∀ u ∈ Metric.ball z0 r, ‖G u‖ ≤ M)
    (X : MixedCoefficientPoint S) (c₁ c₂ : ℂ) (hΛX : ‖X‖ + ‖c₁‖ + ‖c₂‖ ≤ Λ) :
    AnalyticOnNhd ℂ
      (fun u => fderiv ℂ G u (X, ((0 : ℂ), (0 : ℂ))) +
        c₁ * fderiv ℂ G u ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ))) +
        c₂ * fderiv ℂ G u ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ))))
      (Metric.ball z0 r) ∧
    ∀ w ∈ Metric.ball z0 (r / 2),
      ‖fderiv ℂ G w (X, ((0 : ℂ), (0 : ℂ))) +
        c₁ * fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ))) +
        c₂ * fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ)))‖ ≤ 2 * M * Λ / r := by
  have hM2 : 0 ≤ 2 * M := by linarith
  refine ⟨?_, ?_⟩
  · exact ((analyticOnNhd_fderiv_dir hG _).add
      ((analyticOnNhd_const (v := c₁)).mul (analyticOnNhd_fderiv_dir hG _))).add
      ((analyticOnNhd_const (v := c₂)).mul (analyticOnNhd_fderiv_dir hG _))
  · intro w hw
    have hA := norm_fderiv_ball_le hr hG hbd hw (X, ((0 : ℂ), (0 : ℂ)))
    have hB := norm_fderiv_ball_le hr hG hbd hw ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ)))
    have hC := norm_fderiv_ball_le hr hG hbd hw ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ)))
    have hA' : ‖fderiv ℂ G w (X, ((0 : ℂ), (0 : ℂ)))‖ ≤ 2 * M * ‖X‖ / r :=
      hA.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_dir_x_le X) hM2) hr.le)
    have hB' : ‖fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ)))‖ ≤ 2 * M / r :=
      hB.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hM2 norm_dir_L_le) hr.le)
    have hC' : ‖fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ)))‖ ≤ 2 * M / r :=
      hC.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hM2 norm_dir_W_le) hr.le)
    have hs1 := norm_add_le
      (fderiv ℂ G w (X, ((0 : ℂ), (0 : ℂ))) +
        c₁ * fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ))))
      (c₂ * fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ))))
    have hs2 := norm_add_le (fderiv ℂ G w (X, ((0 : ℂ), (0 : ℂ))))
      (c₁ * fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ))))
    simp only [norm_mul] at hs1 hs2
    have hc1 : ‖c₁‖ * ‖fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ)))‖ ≤
        ‖c₁‖ * (2 * M / r) := mul_le_mul_of_nonneg_left hB' (norm_nonneg _)
    have hc2 : ‖c₂‖ * ‖fderiv ℂ G w ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ)))‖ ≤
        ‖c₂‖ * (2 * M / r) := mul_le_mul_of_nonneg_left hC' (norm_nonneg _)
    have hsplit : 2 * M * ‖X‖ / r + ‖c₁‖ * (2 * M / r) + ‖c₂‖ * (2 * M / r) =
        2 * M * (‖X‖ + ‖c₁‖ + ‖c₂‖) / r := by
      field_simp
    have hfin : 2 * M * (‖X‖ + ‖c₁‖ + ‖c₂‖) / r ≤ 2 * M * Λ / r :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΛX hM2) hr.le
    linarith

end Hilbert16.MixedLayers.MixedChargeExpansion
