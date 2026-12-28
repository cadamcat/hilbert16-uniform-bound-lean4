import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
/-!
# The layer exponential on the logarithmic sector
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `‖Complex.exp (-q)‖ = Real.exp (-q.re)` (`Complex.norm_exp`). From `3 * Real.log ‖q‖ < q.re`: `‖q‖ < Real.exp (q.re / 3)` (`Real.log_lt_iff_lt_exp`, `‖q‖ > 0`), so `‖q‖ * ‖exp (-q)‖ < Real.exp (-(2/3) q.re)`. Take `T = 5 + 1/ε + 2 * |Real.log ε|`; then `Real.exp (-(2/3) q.re) < ε`, `Real.exp (-q.re) < ε`, and `‖q‖ ≥ q.re > T > 1/ε` (`Complex.re_le_norm`). -/
/-- For clocks deep in the logarithmic sector the layer exponential and the clock-weighted layer exponential are small and the clock is large. -/
theorem clockSector_small {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, 5 ≤ T ∧ ∀ q ∈ clockSector T 3,
    ‖q‖ * ‖Complex.exp (-q)‖ < ε ∧ ‖Complex.exp (-q)‖ < ε ∧ 1 / ε < ‖q‖ := by
  let T : ℝ := 5 + 1 / ε + 2 * |Real.log ε|
  have hT5 : 5 ≤ T := by
    dsimp [T]
    have : 0 < 1 / ε := by positivity
    have : 0 ≤ |Real.log ε| := abs_nonneg _
    linarith
  refine ⟨T, hT5, ?_⟩
  intro q hq
  have hqre : T < q.re := hq.1
  have hnormpos : 0 < ‖q‖ := by
    have h5 : 5 < q.re := lt_of_le_of_lt hT5 hqre
    linarith [Complex.re_le_norm q]
  have hlog : Real.log ‖q‖ < q.re / 3 := by
    have hslope : 3 * Real.log ‖q‖ < q.re := hq.2
    linarith
  have hnormexp : ‖q‖ < Real.exp (q.re / 3) := by
    rw [Real.log_lt_iff_lt_exp hnormpos] at hlog
    exact hlog
  have hlarge : 3 / 2 * |Real.log ε| < q.re := by
    dsimp [T] at hqre
    have hinv : 0 < 1 / ε := by positivity
    have habs : 0 ≤ |Real.log ε| := abs_nonneg _
    linarith
  have hprod_exp : q.re / 3 - q.re < Real.log ε := by
    have hneg : -(2 / 3 : ℝ) * q.re < -|Real.log ε| := by
      nlinarith [hlarge]
    calc
      q.re / 3 - q.re = -(2 / 3 : ℝ) * q.re := by ring
      _ < -|Real.log ε| := hneg
      _ ≤ Real.log ε := neg_abs_le _
  have hdecay : Real.exp (q.re / 3 - q.re) < ε := by
    calc
      Real.exp (q.re / 3 - q.re) < Real.exp (Real.log ε) :=
        Real.exp_lt_exp.mpr hprod_exp
      _ = ε := Real.exp_log hε
  have hprod : ‖q‖ * ‖Complex.exp (-q)‖ < ε := by
    calc
      ‖q‖ * ‖Complex.exp (-q)‖ = ‖q‖ * Real.exp (-q.re) := by
        rw [Complex.norm_exp, Complex.neg_re]
      _ < Real.exp (q.re / 3) * Real.exp (-q.re) :=
        mul_lt_mul_of_pos_right hnormexp (Real.exp_pos _)
      _ = Real.exp (q.re / 3 - q.re) := by
        rw [← Real.exp_add]
        congr 1
      _ < ε := hdecay
  have hexp_exp : -q.re < Real.log ε := by
    dsimp [T] at hqre
    have hinv : 0 < 1 / ε := by positivity
    have habs : 0 ≤ |Real.log ε| := abs_nonneg _
    have hlarge' : 2 * |Real.log ε| < q.re := by linarith
    calc
      -q.re < -|Real.log ε| := by linarith
      _ ≤ Real.log ε := neg_abs_le _
  have hexp : ‖Complex.exp (-q)‖ < ε := by
    calc
      ‖Complex.exp (-q)‖ = Real.exp (-q.re) := by
        rw [Complex.norm_exp, Complex.neg_re]
      _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr hexp_exp
      _ = ε := Real.exp_log hε
  have hclock : 1 / ε < ‖q‖ := by
    have hinv : 1 / ε < q.re := by
      dsimp [T] at hqre
      have hpos : 0 < 5 + 2 * |Real.log ε| := by positivity
      linarith
    exact hinv.trans_le (Complex.re_le_norm q)
  exact ⟨hprod, hexp, hclock⟩

end Hilbert16.OneRateLayers
