import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.CauchyBounds
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ChargeSeriesDerivative
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Numbering
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.RecipeShape
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Analyticity and local derivative bounds of actual charge summands -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem physicalTerm_analyticAt {S : MixedSpec} (R : MixedComplexRecipe S) (p : ℕ)
    (z : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hF : AnalyticAt ℂ (fun y : MixedCoefficientPoint S × ℂ × ℂ => R.coefficient p y.1 y.2.1 y.2.2)
      (z.2,z.1.1,z.1.2)) (hL : z.1.1 ≠ 0) : AnalyticAt ℂ (physicalTerm R p) z := by
  have hLa : AnalyticAt ℂ (fun y : (ℂ × ℂ) × MixedCoefficientPoint S => y.1.1) z :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S))).analyticAt z
  have hWa : AnalyticAt ℂ (fun y : (ℂ × ℂ) × MixedCoefficientPoint S => y.1.2) z :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S))).analyticAt z
  have hswap : AnalyticAt ℂ
      (fun y : (ℂ × ℂ) × MixedCoefficientPoint S => (y.2,y.1.1,y.1.2)) z := analyticAt_snd.prod (hLa.prod hWa)
  have hc : AnalyticAt ℂ
      (fun y : (ℂ × ℂ) × MixedCoefficientPoint S => R.coefficient p y.2 y.1.1 y.1.2) z := by
    simpa only [Function.comp_def] using hF.comp (f := fun y : (ℂ × ℂ) × MixedCoefficientPoint S => (y.2,y.1.1,y.1.2)) hswap
  exact ((((hc.mul (analyticAt_const.mul hLa).cexp').mul
    (analyticAt_const.mul hWa).cexp').mul (hLa.pow _))).mul ((hLa.inv hL).pow _)

theorem chargeTerm_analyticAt {S : MixedSpec} (R : MixedComplexRecipe S) {c₀ : ℝ}
    (hT : recipeTranslation c₀ R) (hS : recipeSimple R) (ν : ℝ) (p : ℕ)
    (z : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hF : AnalyticAt ℂ (fun y : MixedCoefficientPoint S × ℂ × ℂ => R.coefficient p y.1 y.2.1 y.2.2)
      (z.2,z.1.1,z.1.2)) (hL : z.1.1 ≠ 0) :
    AnalyticAt ℂ (fun y => chargeTerm R c₀ ν y p) z := by
  classical
  have he : (fun y => chargeTerm R c₀ ν y p) = physicalChargeTerm R c₀ ν p :=
    funext (fun y => chargeTerm_eq_physical hT hS ν y p)
  rw [he]
  unfold physicalChargeTerm
  by_cases h : (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν
  · simp only [h, ↓reduceIte]
    exact physicalTerm_analyticAt R p z hF hL
  · simp only [h, ↓reduceIte]
    exact analyticAt_const

/-- A normal value bound gives a normal operator-norm bound for the derivatives
on the ball of half the radius. -/
theorem summand_fderiv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℕ → E → ℂ) (z0 : E) (r : ℝ) (hr : 0 < r)
    (hf : ∀ p, AnalyticOnNhd ℂ (f p) (Metric.ball z0 r))
    (b : ℕ → ℝ) (hb0 : ∀ p, 0 ≤ b p)
    (hb : ∀ p z, z ∈ Metric.ball z0 r → ‖f p z‖ ≤ b p) :
    ∀ p z, z ∈ Metric.ball z0 (r / 2) → ‖fderiv ℂ (f p) z‖ ≤ (2 / r) * b p := by
  intro p z hz
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (div_nonneg (by norm_num) hr.le) (hb0 p))
  intro v
  have h := norm_fderiv_ball_le hr (hf p) (fun y hy => hb p y hy) hz v
  convert h using 1 <;> ring

end Hilbert16.MixedLayers.MixedChargeExpansion
