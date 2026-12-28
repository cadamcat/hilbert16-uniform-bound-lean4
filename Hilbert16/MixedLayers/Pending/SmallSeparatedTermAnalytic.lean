import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallNormalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:737–753,1368–1400`.

The membership test ν in the finite main-charge set is independent of x. In the active case multiply G.analytic T restricted by hroom by the fixed complex scalar mixedSeparatedCoefficient. In the inactive case the function is the constant zero. Constants: exact original coefficient summand; all scalar tree-cost data are independent of the ordinary variable x. -/
theorem mixedSmall_separatedTerm_analytic {S : MixedSpec} (G : MixedTreeCoefficients S)
    (lamRoom : ℝ)
    (hroom : mixedSmallCoefficientRoom G lamRoom ⊆
      mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius))
    (ν : ℝ) (B : ℚ) (l : ℕ) (e : ℤ) (T : OrderedMixedTree S) :
    AnalyticOnNhd ℂ (mixedSmallSeparatedTreeTerm ν B l e T) (mixedSmallCoefficientRoom G lamRoom) := by
  classical
  unfold mixedSmallSeparatedTreeTerm
  by_cases hν : ν ∈ mixedMainCharges T.cost 0
  · have hweight : AnalyticOnNhd ℂ T.weight (mixedSmallCoefficientRoom G lamRoom) :=
      (G.analytic T).mono hroom
    simp only [if_pos hν]
    exact hweight.mul analyticOnNhd_const
  · simp only [if_neg hν]
    exact analyticOnNhd_const

end Hilbert16.MixedLayers
