import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ChargeMonotone
/-!
# The charge quotients are lower sets
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem mixedChartCharge_mono_direct (S : MixedSpec) (h : S.damped = true)
    {ν μ : MixedFastIndex S} (hνμ : ν ≤ μ) :
    mixedChartLeftCharge S ν ≤ mixedChartLeftCharge S μ ∧
      mixedChartRightCharge S ν ≤ mixedChartRightCharge S μ := by
  obtain ⟨hleft, hright⟩ := S.damped_rates h
  constructor
  · simp only [mixedChartLeftCharge, mixedLeftCost, Bool.false_eq_true, ↓reduceIte]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hνμ (Fin.castAdd _ j)))
      (le_of_lt (hleft j).2.1)
  · simp only [mixedChartRightCharge, mixedRightCost, Bool.false_eq_true, ↓reduceIte]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hνμ (Fin.natAdd _ j)))
      (le_of_lt (hright j).2.1)

/- Proof sketch. In the damped model, each charge is a sum of positive intercepts
times index coordinates. Coordinatewise monotonicity gives monotonicity of both
charges term by term; unfolding `IsLowerSet` then gives the result by transitivity
of `<`. -/
/-- In the damped model the output and input charge quotients are lower sets. -/
theorem chargeSets_isLowerSet (S : MixedSpec) (h : S.damped = true) (N : ℕ) :
    IsLowerSet (leftSet S N) ∧ IsLowerSet (rightSet S N) := by
  constructor
  · intro ν μ hνμ hμ
    change mixedChartLeftCharge S μ < N
    change mixedChartLeftCharge S ν < N at hμ
    exact lt_of_le_of_lt (mixedChartCharge_mono_direct S h hνμ).1 hμ
  · intro ν μ hνμ hμ
    change mixedChartRightCharge S μ < N
    change mixedChartRightCharge S ν < N at hμ
    exact lt_of_le_of_lt (mixedChartCharge_mono_direct S h hνμ).2 hμ

end Hilbert16.MixedLayers
