import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! # Comparing powers of `max (|w|, q)` and of `|w|` -/

noncomputable section

namespace Hilbert16.AdditiveA

/- Proof sketch. From `o q / 2 ≤ w` and `o ≤ 1`: `q ≤ (2 / o) w` and `w ≤ (2 / o) w`, so
`max w q ≤ (2 / o) w`; `Real.rpow_le_rpow` and `Real.mul_rpow` give
`(max w q) ^ wt ≤ (2 / o) ^ wt * w ^ wt ≤ (2 / o) ^ WD * w ^ wt` (`2 / o ≥ 1`,
`Real.rpow_le_rpow_of_exponent_le`). For the second claim: if `1 ≤ w` then `1 ≤ w ^ wt` and
`1 ≤ (2/o) ^ WD`; otherwise `o / 2 ≤ w < 1` (`q ≥ 1`), so `w ^ wt ≥ w ^ WD ≥ (o / 2) ^ WD`
(`Real.rpow_le_rpow_of_exponent_ge`), and `(2 / o) ^ WD * (o / 2) ^ WD = 1`. -/
/-- Powers of `max (w, q)` against powers of `w` when `w ≥ o q / 2`. -/
theorem weight_absorb {o q w wt WD : ℝ} (ho : 0 < o) (ho1 : o ≤ 1) (hq : 1 ≤ q)
    (hw : o * q / 2 ≤ w) (h0 : 0 ≤ wt) (h1 : wt ≤ WD) :
    (max w q) ^ wt ≤ (2 / o) ^ WD * w ^ wt ∧ 1 ≤ (2 / o) ^ WD * w ^ wt := by
  have hCpos : 0 < 2 / o := by positivity
  have hCge : 1 ≤ 2 / o := (le_div_iff₀ ho).2 (by linarith [ho1])
  have hWD : 0 ≤ WD := h0.trans h1
  have hOq : o ≤ o * q := by
    nlinarith [mul_le_mul_of_nonneg_left hq ho.le]
  have hhalf : o / 2 ≤ w := by
    nlinarith [hOq]
  have hwpos : 0 < w := (div_pos ho (by norm_num)).trans_le hhalf
  have hOqw : o * q ≤ 2 * w := by
    simpa [mul_comm] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).1 hw
  have hqle : q ≤ (2 / o) * w := by
    have hq' : q ≤ (2 * w) / o :=
      (le_div_iff₀ ho).2 (by nlinarith [hOqw])
    calc
      q ≤ (2 * w) / o := hq'
      _ = (2 / o) * w := by field_simp [ne_of_gt ho]
  have hwl : w ≤ (2 / o) * w := by
    calc
      w = 1 * w := by ring
      _ ≤ (2 / o) * w := mul_le_mul_of_nonneg_right hCge hwpos.le
  have hmax : max w q ≤ (2 / o) * w := max_le hwl hqle
  constructor
  · calc
      (max w q) ^ wt ≤ ((2 / o) * w) ^ wt :=
        Real.rpow_le_rpow (le_trans hwpos.le (le_max_left w q)) hmax h0
      _ = (2 / o) ^ wt * w ^ wt := Real.mul_rpow (le_of_lt hCpos) hwpos.le
      _ ≤ (2 / o) ^ WD * w ^ wt :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hCge h1)
          (Real.rpow_nonneg hwpos.le wt)
  · by_cases hw1 : 1 ≤ w
    · calc
        1 = 1 * 1 := by ring
        _ ≤ (2 / o) ^ WD * w ^ wt :=
          mul_le_mul (Real.one_le_rpow hCge hWD) (Real.one_le_rpow hw1 h0)
            (by norm_num) (by positivity)
    · have hwlt : w < 1 := lt_of_not_ge hw1
      have hRw : 1 ≤ (2 / o) * w := by
        calc
          1 = (2 / o) * (o / 2) := by field_simp [ne_of_gt ho]
          _ ≤ (2 / o) * w := mul_le_mul_of_nonneg_left hhalf (le_of_lt hCpos)
      have hwpow : w ^ WD ≤ w ^ wt :=
        Real.rpow_le_rpow_of_exponent_ge hwpos hwlt.le h1
      have hprod : 1 ≤ (2 / o) ^ WD * w ^ WD := by
        calc
          1 ≤ ((2 / o) * w) ^ WD := Real.one_le_rpow hRw hWD
          _ = (2 / o) ^ WD * w ^ WD := Real.mul_rpow (le_of_lt hCpos) hwpos.le
      calc
        1 ≤ (2 / o) ^ WD * w ^ WD := hprod
        _ ≤ (2 / o) ^ WD * w ^ wt :=
          mul_le_mul_of_nonneg_left hwpow (Real.rpow_nonneg (le_of_lt hCpos) WD)

end Hilbert16.AdditiveA
