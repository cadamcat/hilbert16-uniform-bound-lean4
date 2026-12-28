import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.CoefficientSlices
import Hilbert16.MixedLayers.RecipeDerivative
/-! # Joint coefficient analyticity under complex recipe derivatives -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem derivative_coefficient_analytic {S : MixedSpec} (R : MixedComplexRecipe S)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ)
    (U : Set (MixedCoefficientPoint S × ℂ × ℂ)) (hU : IsOpen U)
    (hR : ∀ p, AnalyticOnNhd ℂ
      (fun z : MixedCoefficientPoint S × ℂ × ℂ => R.coefficient p z.1 z.2.1 z.2.2) U) :
    ∀ p, AnalyticOnNhd ℂ
      (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
        (MixedComplexRecipe.derivative v vL vW R).coefficient p z.1 z.2.1 z.2.2) U := by
  intro p
  by_cases hp : p % 11 = 0
  · have ha := (ContinuousLinearMap.apply ℂ ℂ (v.2, v.1.1, v.1.2)).comp_analyticOnNhd
      (hR (p / 11)).fderiv
    apply ha.congr hU
    intro z hz
    have he := fderiv_joint_apply ((hR (p / 11) z hz).differentiableAt) v.2 v.1.1 v.1.2
    simpa only [MixedComplexRecipe.derivative, hp, ↓reduceIte,
      ContinuousLinearMap.apply_apply, Function.comp_def] using he
  · simpa only [MixedComplexRecipe.derivative, hp, ↓reduceIte] using
      (analyticOnNhd_const (v := mixedMonomialFactor (R.monomial (p / 11)) vL vW (p % 11))).mul
        (hR (p / 11))

theorem jet_coefficient_analytic {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (R : MixedComplexRecipe S)
    (U : Set (MixedCoefficientPoint S × ℂ × ℂ)) (hU : IsOpen U)
    (hR : ∀ p, AnalyticOnNhd ℂ
      (fun z : MixedCoefficientPoint S × ℂ × ℂ => R.coefficient p z.1 z.2.1 z.2.2) U)
    (word : List (Fin a)) :
    ∀ p, AnalyticOnNhd ℂ
      (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
        (MixedComplexRecipe.jet C word R).coefficient p z.1 z.2.1 z.2.2) U := by
  induction word with
  | nil => exact hR
  | cons j rest ih => exact derivative_coefficient_analytic _ _ _ _ U hU ih

end Hilbert16.MixedLayers.MixedChargeExpansion
