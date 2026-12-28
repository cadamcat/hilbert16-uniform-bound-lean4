import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.FastEndpointChargeSupport
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

/-- The removable value at infinite slope of the zero function is zero, because the punctured
limit of a constant function is that constant. -/
private theorem fastInfinityExtension_zero :
    fastInfinityExtension (fun _ => (0 : ℂ)) = fun _ => 0 := by
  funext h
  unfold fastInfinityExtension
  split_ifs
  · exact tendsto_const_nhds.limUnder_eq
  · rfl

/-- A forbidden endpoint index gives the zero ordinary coefficient function.
Source: `08-mixed.tex:1011–1022,1368–1374`. -/
theorem fastTerminalCoefficient_eq_zero_of_index {S : MixedSpec} (h : S.damped = true)
    (delta : ℝ) (hd : 0 < delta)
    (hl : ∀ i, delta ≤ (S.left.intercept i : ℝ)) (hr : ∀ j, delta ≤ (S.right.intercept j : ℝ))
    (t : MixedFastRecipeIndex) (ht : ¬ fastRecipeIndexAllowed S delta t) :
    fastTerminalCoefficient S t.1 t.2.1 t.2.2.1 t.2.2.2 = fun _ => 0 := by
  funext x
  simp only [fastTerminalCoefficient]
  by_cases hE : fastEndpointCharge S t.2.1
  · have hlt : ((t.2.1 : ℚ) : ℝ) < delta * (t.2.2.1 : ℝ) := by
      by_contra hle
      exact ht (And.intro hE (not_lt.mp hle))
    refine (tsum_congr fun μ => ?_).trans tsum_zero
    by_cases hμ : mixedChartLeftCharge S μ.1 + mixedChartRightCharge S μ.2 = t.2.1
    · have hcharge : ((mixedChartLeftCharge S μ.1 + mixedChartRightCharge S μ.2 : ℚ) : ℝ) <
          delta * (t.2.2.1 : ℝ) := by
        rw [hμ]
        exact hlt
      have hzero : fastEndpointFactor S t.1 t.2.2.1 μ.1 μ.2 x.2.2.2 x.2.2.1 = fun _ => 0 :=
        funext fun c => fastEndpointFactor_eq_zero_of_charge h delta hd hl hr t.1 t.2.2.1 μ.1 μ.2
          hcharge x.2.2.2 x.2.2.1 c
      rw [if_pos hμ, hzero, fastInfinityExtension_zero]
      simp
    · rw [if_neg hμ]
  · refine (tsum_congr fun μ => ?_).trans tsum_zero
    rw [if_neg]
    exact fun hμ => hE (Exists.intro μ.1 (Exists.intro μ.2 hμ))

end Hilbert16.MixedLayers
