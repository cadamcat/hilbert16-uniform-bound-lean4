import Hilbert16.MixedLayers.GeometricGevreyDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:737–768`.

Use log eta<0, log2>0 and sqrt eta<1. All chosen minima are positive. Their inequalities give small_le, cut_le and both error-rate comparisons. Tsum majorant is nonnegative; positive C and1-sqrt eta make the error bound positive. The larger coefficient4 covers the high coefficient2. Nat.floor_le and Nat.lt_floor_add_one give both pointwise degree budgets; the budget rate has the same upper bound for every eps.
Constants: all parameters depend only on geometric data; no analytic family appears. -/
theorem geometricGevrey_parameter_facts {I : Type*} (D : GeometricGevreyData I) : GeometricGevreyParameterFacts D := by
  have hrho : 0 < D.radius := D.radius_positive
  have heta0 : 0 < D.ratio := D.ratio_positive
  have heta1 : D.ratio < 1 := D.ratio_small
  have hlog : Real.log D.ratio < 0 := Real.log_neg heta0 heta1
  have hdecay : 0 < -Real.log D.ratio := neg_pos.mpr hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hscale : 0 < (-Real.log D.ratio) * D.radius / 16 := by positivity
  have hexp : 0 < Real.exp ((-Real.log D.ratio) / 8) := Real.exp_pos _
  have hcutpos : 0 < geometricGevreyCutoff D.radius D.ratio := by
    unfold geometricGevreyCutoff
    exact lt_min (by norm_num) hscale
  have hsmallpos : 0 < geometricGevreySmallRadius D.radius := by
    unfold geometricGevreySmallRadius
    exact lt_min (by norm_num) (by positivity)
  have hsqrt : Real.sqrt D.ratio < 1 := by
    nlinarith [Real.sq_sqrt (le_of_lt heta0)]
  have hden : 0 < 1 - Real.sqrt D.ratio := by linarith
  have htsum : 0 ≤ ∑' i : I, D.majorant i :=
    tsum_nonneg (fun i => D.nonnegative i)
  have hhigh : 0 ≤
      2 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) /
        (1 - Real.sqrt D.ratio) := by
    apply div_nonneg
    · exact mul_nonneg
        (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) D.fiberConstant_positive.le)
        hexp.le
    · exact hden.le
  have hprod : 0 ≤ (-Real.log D.ratio) * D.radius :=
    mul_nonneg hdecay.le hrho.le
  refine {
    cut_positive := hcutpos
    rate_positive := ?_
    bound_positive := ?_
    small_positive := hsmallpos
    small_le := ?_
    cut_le := ?_
    rate_low := ?_
    rate_high := ?_
    budget_rate_high := ?_
    floor_upper := ?_
    floor_lower := ?_
    high_nonnegative := hhigh
    bound_covers := ?_ }
  · unfold geometricGevreyRate geometricGevreyBudgetRate
    exact lt_min (mul_pos hcutpos hlog2) hscale
  · unfold geometricGevreyBound
    have hterm : 0 <
        4 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) /
          (1 - Real.sqrt D.ratio) := by
      apply div_pos
      · exact mul_pos
          (mul_pos (by norm_num : 0 < (4 : ℝ)) D.fiberConstant_positive) hexp
      · exact hden
    linarith
  · unfold geometricGevreySmallRadius
    exact min_le_right _ _
  · unfold geometricGevreyCutoff
    exact min_le_right _ _
  · unfold geometricGevreyRate geometricGevreyBudgetRate
    exact min_le_left _ _
  · unfold geometricGevreyRate geometricGevreyBudgetRate
    calc
      _ ≤ (-Real.log D.ratio) * D.radius / 16 := min_le_right _ _
      _ ≤ (-Real.log D.ratio) * D.radius / 8 := by nlinarith [hprod]
  · intro eps
    unfold geometricGevreyBudgetRate
    calc
      _ ≤ (-Real.log D.ratio) * D.radius / 16 := min_le_right _ _
      _ ≤ (-Real.log D.ratio) * D.radius / 8 := by nlinarith [hprod]
  · intro t ht
    have hx : 0 ≤ geometricGevreyCutoff D.radius D.ratio / t :=
      div_nonneg hcutpos.le ht.le
    have hf :
        (⌊geometricGevreyCutoff D.radius D.ratio / t⌋₊ : ℝ) ≤
          geometricGevreyCutoff D.radius D.ratio / t := Nat.floor_le hx
    calc
      _ ≤ (geometricGevreyCutoff D.radius D.ratio / t) * t :=
        mul_le_mul_of_nonneg_right hf ht.le
      _ = geometricGevreyCutoff D.radius D.ratio := by
        field_simp [ne_of_gt ht]
  · intro t ht
    apply le_of_lt
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one
      (geometricGevreyCutoff D.radius D.ratio / t)
  · unfold geometricGevreyBound
    have hdouble :
        4 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) /
          (1 - Real.sqrt D.ratio) =
        2 * (2 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) /
          (1 - Real.sqrt D.ratio)) := by ring
    rw [hdouble]
    linarith [hhigh]

end Hilbert16.MixedLayers
