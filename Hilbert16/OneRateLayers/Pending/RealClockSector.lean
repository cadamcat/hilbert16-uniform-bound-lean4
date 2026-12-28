import Hilbert16.OneRateLayers.PassageSetup
/-!
# Large real clocks lie in the logarithmic sector
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma real_log_five_lt_five_thirds : Real.log 5 < 5 / 3 := by
  have hpow : (5 : ℝ) < (21 / 20 : ℝ) ^ 33 := by norm_num
  have hpowlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 5) hpow
  rw [Real.log_pow] at hpowlog
  have hsmall := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 21 / 20)
  norm_num at hsmall
  nlinarith

/- Proof sketch. `re (q : ℂ) = q` and `‖(q : ℂ)‖ = q` (`Complex.norm_of_nonneg`). The map
`x ↦ x - 3 log x` is monotone on `[3, ∞)` (derivative `1 - 3 / x`, or compare
`log x - log 5 = log (x / 5) ≤ x / 5 - 1`), and it is positive at `5`: `log 5 = 2 log 2 + log (5/4)
≤ 2 · 0.6931471808 + 1/4 < 5/3` (`Real.log_two_lt_d9`, `Real.log_le_sub_one_of_pos`). -/
/-- Real clocks larger than a threshold of at least five lie in the sector of slope three. -/
theorem real_mem_clockSector {T q : ℝ} (hT : 5 ≤ T) (hq : T < q) : (q : ℂ) ∈ clockSector T 3 := by
  have hq5 : (5 : ℝ) < q := lt_of_le_of_lt hT hq
  have hqpos : 0 < q := by linarith
  have hratio_pos : 0 < q / 5 := div_pos hqpos (by norm_num)
  have hratio_bound : Real.log (q / 5) ≤ q / 5 - 1 :=
    Real.log_le_sub_one_of_pos hratio_pos
  have hfactor : (5 : ℝ) * (q / 5) = q := by ring
  have hlog_factor : Real.log q = Real.log 5 + Real.log (q / 5) := by
    calc
      Real.log q = Real.log (5 * (q / 5)) := congrArg Real.log hfactor.symm
      _ = Real.log 5 + Real.log (q / 5) :=
        Real.log_mul (by norm_num) (ne_of_gt hratio_pos)
  have hlogq : 3 * Real.log q < q := by
    rw [hlog_factor]
    nlinarith [real_log_five_lt_five_thirds]
  change T < (q : ℂ).re ∧ 3 * Real.log ‖(q : ℂ)‖ < (q : ℂ).re
  constructor
  · simpa using hq
  · simpa only [Complex.ofReal_re, Complex.norm_of_nonneg hqpos.le] using hlogq

end Hilbert16.OneRateLayers
