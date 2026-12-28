import Hilbert16.OneRateLayers.PassageSetup
/-!
# Large real clocks lie in the inner logarithmic sector
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma real_log_fourteen_lt_three : Real.log 14 < 3 := by
  have hpow : (14 : ℝ) < (11 / 10 : ℝ) ^ 28 := by norm_num
  have hpowlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 14) hpow
  rw [Real.log_pow] at hpowlog
  have hsmall := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10)
  norm_num at hsmall
  push_cast at hpowlog
  nlinarith

/- Proof sketch. `((q : ℂ)).re = q`, `‖(q : ℂ)‖ = q` (`Complex.norm_of_nonneg`, `q > 14`). Need `4 * Real.log q < q`. The map `x ↦ x - 4 log x` is increasing on `[4, ∞)`; directly: `Real.log q = Real.log 14 + Real.log (q / 14) ≤ Real.log 14 + q / 14 - 1` (`Real.log_le_sub_one_of_pos`), and `Real.log 14 < 2.64` (e.g. `14 < (11/10)^28`, or `Real.log 14 = Real.log 2 + Real.log 7` with `Real.log_two_lt_d9` and `Real.log 7 < 1.95`), so `4 * Real.log q < 10.56 + 4q/14 - 4 < q` for `q ≥ 14`. -/
/-- Real clocks larger than `T + 9`, `T ≥ 5`, lie in the sector `(T + 9, 4)`. -/
theorem real_mem_clockSector_inner {T q : ℝ} (hT : 5 ≤ T) (hq : T + 9 < q) :
    (q : ℂ) ∈ clockSector (T + 9) 4 := by
  have hq14 : (14 : ℝ) < q := by linarith
  have hqpos : 0 < q := by linarith
  have hratio_pos : 0 < q / 14 := div_pos hqpos (by norm_num)
  have hratio_bound : Real.log (q / 14) ≤ q / 14 - 1 :=
    Real.log_le_sub_one_of_pos hratio_pos
  have hfactor : (14 : ℝ) * (q / 14) = q := by ring
  have hlog_factor : Real.log q = Real.log 14 + Real.log (q / 14) := by
    calc
      Real.log q = Real.log (14 * (q / 14)) := congrArg Real.log hfactor.symm
      _ = Real.log 14 + Real.log (q / 14) :=
        Real.log_mul (by norm_num) (ne_of_gt hratio_pos)
  have hlogq : 4 * Real.log q < q := by
    rw [hlog_factor]
    linarith [real_log_fourteen_lt_three]
  change T + 9 < (q : ℂ).re ∧ 4 * Real.log ‖(q : ℂ)‖ < (q : ℂ).re
  constructor
  · simpa using hq
  · simpa only [Complex.ofReal_re, Complex.norm_of_nonneg hqpos.le] using hlogq

end Hilbert16.OneRateLayers
