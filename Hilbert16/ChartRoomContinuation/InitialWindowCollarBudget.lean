import Hilbert16.Blueprint.FlagGeometry
/-! # A numerical threshold for the good-collar allowance -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint

/-- A residual of order at least three on a window of radius six divided by
the rate is bounded by half a good collar at a fixed numerical threshold.
The same threshold applies to all columns with the indicated constant and
angle bounds. Source: `02-flags.tex:581–619`, `04-calculus.tex:795–812`. -/
theorem initialWindow_error_le_half_collar
    {q : ℕ} (order : 3 ≤ q) {L C ε rate : ℝ}
    (Cpositive : 0 < C) (εpositive : 0 < ε) (rateOne : 1 ≤ rate)
    (ready : (2 * C * L * 6 ^ q) / ε ≤ rate) :
    L * (6 / rate) ^ q ≤ ε / (2 * (C * rate ^ 2)) := by
  have ratePositive := zero_lt_one.trans_le rateOne
  have factorPositive : 0 < 2 * C := mul_pos (by norm_num) Cpositive
  have ready' := (div_le_iff₀ εpositive).mp ready
  have ratePower : rate ≤ rate ^ (q - 2) := by
    simpa only [pow_one] using pow_le_pow_right₀ rateOne (by omega : 1 ≤ q - 2)
  have coefficient : L * 6 ^ q ≤ ε / (2 * C) * rate ^ (q - 2) := by
    calc
      L * 6 ^ q = (2 * C * L * 6 ^ q) / (2 * C) := by
        rw [show 2 * C * L * 6 ^ q = L * 6 ^ q * (2 * C) by ring, mul_div_cancel_right₀ _ factorPositive.ne']
      _ ≤ rate * ε / (2 * C) := div_le_div_of_nonneg_right ready' factorPositive.le
      _ = ε / (2 * C) * rate := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ratePower (by positivity)
  calc
    L * (6 / rate) ^ q = L * 6 ^ q / rate ^ q := by rw [div_pow, mul_div_assoc]
    _ ≤ (ε / (2 * C) * rate ^ (q - 2)) / rate ^ q :=
      div_le_div_of_nonneg_right coefficient (pow_nonneg ratePositive.le _)
    _ = ε / (2 * (C * rate ^ 2)) := by
      have denominator : rate ^ q = rate ^ (q - 2) * rate ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ q)]
      rw [denominator]
      field_simp [Cpositive.ne', ratePositive.ne'] <;> ring

#print axioms initialWindow_error_le_half_collar

end Hilbert16.FramePolynomial.ChartRoomAssembly
