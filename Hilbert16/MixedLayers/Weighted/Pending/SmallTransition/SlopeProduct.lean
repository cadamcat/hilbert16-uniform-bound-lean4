import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallCostDefs
/-!
# The negative slope constant against the slope fraction
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A negative part of a slope against a positive intercept is at most the absolute slope divided by the
intercept, which is the value `smallPositiveIntercept` takes at a positive intercept. Otherwise the term is `0`. -/
private theorem slopeTerm_le (s a : ℚ) :
    (if 0 < a then max 0 (-(s : ℝ) / (a : ℝ)) else 0) ≤ |(s : ℝ)| / |smallPositiveIntercept a| := by
  by_cases ha : 0 < a
  · have hpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hint : smallPositiveIntercept a = (a : ℝ) := by
      unfold smallPositiveIntercept
      rw [if_neg (not_le.mpr ha)]
    rw [if_pos ha, hint, abs_of_pos hpos]
    exact max_le (div_nonneg (abs_nonneg _) hpos.le)
      (div_le_div_of_nonneg_right (neg_le_abs _) hpos.le)
  · rw [if_neg ha]
    positivity

/- Proof sketch. Put `Dₛ := 1 + ∑ j, |slope_L j| / |smallPositiveIntercept (intercept_L j)| + ∑ j, |slope_R j| / |…|`,
so `mixedSmallSlope S = 1 / (64 Dₛ)` with `Dₛ ≥ 1`. Termwise, `(if 0 < c then max 0 (-s / c) else 0) ≤ |s| / |smallPositiveIntercept c|`:
if `0 < c` then `smallPositiveIntercept c = c` (`unfold smallPositiveIntercept`, `if_neg (not_le.mpr _)`), and
`max 0 (-s/c) ≤ |s|/c` (`neg_le_abs`, `div_le_div_of_nonneg_right`, `abs_nonneg`); otherwise `0 ≤ |s|/|…|`
(`positivity`). Sum (`Finset.sum_le_sum`) to get `mixedNegativeSlopeConstant S ≤ Dₛ`, then
`K₀ * (1 / (64 Dₛ)) ≤ Dₛ / (64 Dₛ) = 1/64` (`div_le_div_iff₀`, `field_simp`). -/
/-- The negative slope constant times the slope fraction is at most `1/64`. -/
theorem mixedNegativeSlopeConstant_mul_smallSlope_le (S : MixedSpec) :
    mixedNegativeSlopeConstant S * mixedSmallSlope S ≤ 1 / 64 := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 + ∑ j, |(S.left.slope j : ℝ)| / |smallPositiveIntercept (S.left.intercept j)| +
      ∑ j, |(S.right.slope j : ℝ)| / |smallPositiveIntercept (S.right.intercept j)| := ⟨_, rfl⟩
  have hL : 0 ≤ ∑ j, |(S.left.slope j : ℝ)| / |smallPositiveIntercept (S.left.intercept j)| :=
    Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hR : 0 ≤ ∑ j, |(S.right.slope j : ℝ)| / |smallPositiveIntercept (S.right.intercept j)| :=
    Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hDpos : 0 < D := by linarith
  have hK : mixedNegativeSlopeConstant S ≤ D := by
    unfold mixedNegativeSlopeConstant
    have h1 : ∑ j, (if 0 < S.left.intercept j then max 0 (-(S.left.slope j : ℝ) / (S.left.intercept j : ℝ)) else 0) ≤
        ∑ j, |(S.left.slope j : ℝ)| / |smallPositiveIntercept (S.left.intercept j)| :=
      Finset.sum_le_sum fun j _ => slopeTerm_le (S.left.slope j) (S.left.intercept j)
    have h2 : ∑ j, (if 0 < S.right.intercept j then max 0 (-(S.right.slope j : ℝ) / (S.right.intercept j : ℝ)) else 0) ≤
        ∑ j, |(S.right.slope j : ℝ)| / |smallPositiveIntercept (S.right.intercept j)| :=
      Finset.sum_le_sum fun j _ => slopeTerm_le (S.right.slope j) (S.right.intercept j)
    linarith
  have hσ : mixedSmallSlope S = 1 / (64 * D) := by
    unfold mixedSmallSlope
    rw [hD]
  have hDne : D ≠ 0 := hDpos.ne'
  rw [hσ]
  calc mixedNegativeSlopeConstant S * (1 / (64 * D)) ≤ D * (1 / (64 * D)) :=
        mul_le_mul_of_nonneg_right hK (one_div_nonneg.mpr (by linarith))
    _ = 1 / 64 := by field_simp

end Hilbert16.MixedLayers
