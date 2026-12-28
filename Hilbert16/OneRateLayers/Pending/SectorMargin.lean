import Hilbert16.OneRateLayers.PassageSetup
/-!
# The passage sector lies in a wider sector with a unit margin
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Let `w ∈ ball q 1`. Then `w.re > q.re - 1 > T + 8 > T` (`Complex.abs_re_le_abs`, `norm_sub_rev`). Also `‖q‖ ≥ q.re > T + 9 ≥ 14`, so `Real.log ‖q‖ ≥ Real.log 14 > 2` (`Real.add_one_lt_exp`/`Real.lt_log_iff_exp_lt`: `exp 2 < 7.4 < 14`). `‖w‖ ≤ ‖q‖ + 1 = ‖q‖ (1 + 1/‖q‖)`, so if `‖w‖ > 0` then `Real.log ‖w‖ ≤ Real.log ‖q‖ + 1 / ‖q‖ ≤ Real.log ‖q‖ + 1/14` (`Real.log_le_log`, `Real.log_mul`, `Real.log_le_sub_one_of_pos`); if `‖w‖ = 0` then `Real.log ‖w‖ = 0` and the claim follows from `w.re > 0`. Hence `3 * Real.log ‖w‖ ≤ 3 * Real.log ‖q‖ + 3/14 < 4 * Real.log ‖q‖ - 1 < q.re - 1 < w.re`, using `Real.log ‖q‖ > 2 > 1 + 3/14`. -/
/-- Clocks of the sector `(T + 9, 4)` have a unit disk inside the sector `(T, 3)`. -/
theorem clockSector_ball_subset {T : ℝ} (hT : 5 ≤ T) {q : ℂ} (hq : q ∈ clockSector (T + 9) 4) :
    Metric.ball q 1 ⊆ clockSector T 3 := by
  intro w hw
  have hq' : T + 9 < q.re ∧ 4 * Real.log ‖q‖ < q.re := hq
  obtain ⟨hqre, hqlog⟩ := hq'
  have hwq : ‖w - q‖ < 1 := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hw
  -- the real part of w is within 1 of the real part of q
  have hre : q.re - 1 < w.re := by
    have h1 : |w.re - q.re| < 1 := by
      rw [← Complex.sub_re]
      exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hwq
    have h2 := (abs_lt.mp h1).1
    linarith
  -- q has norm at least 14
  have hqnorm : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have hb14 : (14 : ℝ) ≤ ‖q‖ := by linarith
  have hbpos : 0 < ‖q‖ := by linarith
  -- the norm of w is at most ‖q‖ + 1
  have hwnorm : ‖w‖ ≤ ‖q‖ + 1 := by
    have h1 := norm_sub_norm_le w q
    linarith
  -- log ‖q‖ > 3/2, since exp (3/2) ≤ 8 < 14 ≤ ‖q‖
  have hlogq : 3 / 2 < Real.log ‖q‖ := by
    rw [Real.lt_log_iff_exp_lt hbpos]
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hprod : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hinv : (1 : ℝ) - 1 / 2 ≤ Real.exp (-(1 / 2)) := by
      have := Real.add_one_le_exp (-(1 / 2))
      linarith
    have hhalf : Real.exp (1 / 2) ≤ 2 := by nlinarith
    have hcube : Real.exp (3 / 2) = Real.exp (1 / 2) * Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) ≤ 4 := by nlinarith
    have hexp32 : Real.exp (3 / 2) ≤ 8 := by
      rw [hcube]
      nlinarith
    linarith
  -- log ‖w‖ ≤ log ‖q‖ + 1/14
  have hlogw : Real.log ‖w‖ ≤ Real.log ‖q‖ + 1 / 14 := by
    rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
    · rw [← h0, Real.log_zero]
      linarith
    · have hdiv : ‖w‖ / ‖q‖ ≤ 1 + 1 / 14 := by
        rw [div_le_iff₀ hbpos]
        linarith
      have hl := Real.log_le_sub_one_of_pos (div_pos hpos hbpos)
      rw [Real.log_div hpos.ne' hbpos.ne'] at hl
      linarith
  show T < w.re ∧ 3 * Real.log ‖w‖ < w.re
  constructor
  · linarith
  · linarith

end Hilbert16.OneRateLayers
