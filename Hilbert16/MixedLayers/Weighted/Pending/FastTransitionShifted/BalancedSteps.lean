import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
/-!
# A nonzero balanced layer index has a positive number of damping steps
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. By contradiction: if the steps vanish, `hsteps` gives `mixedChartLeftCharge S μ = 0`, and the balance
`mixedChartImbalance S μ = right − left = 0` gives `mixedChartRightCharge S μ = 0`. Both are sums
`∑_j I_j μ_j` with all intercepts `I_j > 0` (`S.damped_rates h`) and `μ_j ≥ 0` (`mixedLeftCost`, `mixedRightCost`, slope
flag `false`), so every term vanishes (`Finset.sum_eq_zero_iff_of_nonneg`), hence `μ (Fin.castAdd _ j) = 0` and
`μ (Fin.natAdd _ j) = 0` for all `j`; by `Fin.addCases` this is `μ = 0`, against `hμ`. -/
/-- A nonzero balanced layer index of a damped specification has at least one damping step. -/
theorem one_le_fastDampingSteps_of_balanced (S : MixedSpec) (h : S.damped = true) (μ : MixedFastIndex S)
    (hμ : μ ≠ 0) (hbal : mixedChartImbalance S μ = 0)
    (hsteps : (fastDampingSteps S false μ : ℚ) * fastOmega S = mixedChartLeftCharge S μ) :
    1 ≤ fastDampingSteps S false μ := by
  by_contra hlt
  have hzero : fastDampingSteps S false μ = 0 := by omega
  have hleft : mixedChartLeftCharge S μ = 0 := by
    rw [← hsteps, hzero, Nat.cast_zero, zero_mul]
  have hright : mixedChartRightCharge S μ = 0 := by
    unfold mixedChartImbalance at hbal
    rw [hleft, sub_zero] at hbal
    exact hbal
  obtain ⟨hl, hr⟩ := S.damped_rates h
  have hL : ∑ j, S.left.intercept j * (μ (Fin.castAdd S.right.count j) : ℚ) = 0 := by
    unfold mixedChartLeftCharge mixedLeftCost at hleft
    simpa using hleft
  have hR : ∑ j, S.right.intercept j * (μ (Fin.natAdd S.left.count j) : ℚ) = 0 := by
    unfold mixedChartRightCharge mixedRightCost at hright
    simpa using hright
  have hLnn : ∀ j ∈ (Finset.univ : Finset (Fin S.left.count)),
      0 ≤ S.left.intercept j * (μ (Fin.castAdd S.right.count j) : ℚ) :=
    fun j _ => mul_nonneg (le_of_lt (hl j).2.1) (Nat.cast_nonneg _)
  have hRnn : ∀ j ∈ (Finset.univ : Finset (Fin S.right.count)),
      0 ≤ S.right.intercept j * (μ (Fin.natAdd S.left.count j) : ℚ) :=
    fun j _ => mul_nonneg (le_of_lt (hr j).2.1) (Nat.cast_nonneg _)
  have hL0 := (Finset.sum_eq_zero_iff_of_nonneg hLnn).mp hL
  have hR0 := (Finset.sum_eq_zero_iff_of_nonneg hRnn).mp hR
  have hLμ : ∀ j, μ (Fin.castAdd S.right.count j) = 0 := by
    intro j
    rcases mul_eq_zero.mp (hL0 j (Finset.mem_univ j)) with h1 | h1
    · exact absurd h1 (hl j).2.1.ne'
    · exact_mod_cast h1
  have hRμ : ∀ j, μ (Fin.natAdd S.left.count j) = 0 := by
    intro j
    rcases mul_eq_zero.mp (hR0 j (Finset.mem_univ j)) with h1 | h1
    · exact absurd h1 (hr j).2.1.ne'
    · exact_mod_cast h1
  have key : ∀ i, μ i = 0 := fun i =>
    Fin.addCases (motive := fun i => μ i = 0) hLμ hRμ i
  exact hμ (funext key)

end Hilbert16.MixedLayers
