import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Monotonicity of the layer charges
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. In the damped model every intercept is positive (`S.damped_rates h`),
and `mixedLeftCost S false μ = ∑ j, S.left.intercept j * μ (castAdd _ j)` (unfold
`mixedChartLeftCharge`, `mixedLeftCost`; `if false` reduces). Compare termwise
(`Finset.sum_le_sum`, `mul_le_mul_of_nonneg_left`, `Nat.cast_le.mpr (hνμ _)`); the same for
the right charge with `Fin.natAdd`. -/
/-- In the damped model both layer charges are monotone in the fast index. -/
theorem mixedChartCharge_mono (S : MixedSpec) (h : S.damped = true)
    {ν μ : MixedFastIndex S} (hνμ : ν ≤ μ) :
    mixedChartLeftCharge S ν ≤ mixedChartLeftCharge S μ ∧
      mixedChartRightCharge S ν ≤ mixedChartRightCharge S μ := by
  obtain ⟨h_left, h_right⟩ := S.damped_rates h
  constructor
  · change (∑ j, S.left.intercept j * (ν (Fin.castAdd S.right.count j) : ℚ)) ≤
      ∑ j, S.left.intercept j * (μ (Fin.castAdd S.right.count j) : ℚ)
    apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left
    · exact Nat.cast_le.mpr (hνμ (Fin.castAdd S.right.count j))
    · exact le_of_lt (h_left j).2.1
  · change (∑ j, S.right.intercept j * (ν (Fin.natAdd S.left.count j) : ℚ)) ≤
      ∑ j, S.right.intercept j * (μ (Fin.natAdd S.left.count j) : ℚ)
    apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left
    · exact Nat.cast_le.mpr (hνμ (Fin.natAdd S.left.count j))
    · exact le_of_lt (h_right j).2.1

end Hilbert16.MixedLayers
