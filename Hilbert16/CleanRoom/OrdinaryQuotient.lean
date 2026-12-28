import Hilbert16.CleanRoom.PowerMove
/-! # The loss in an ordinary relative comparison

Divide the absolute error of the polynomial by the current
monomial. For the inverse use the computed unit times the
polynomial, which equals that same monomial. One spare power
keeps the old divisor separated from zero at the required scale.
Source: `05-elimination.tex:295–317,439–462,475–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {B a : ℕ} {w d t u g : ℝ}

theorem ordinary_quotient (pos : 0 < w) (small : w ≤ 1) (low : w ^ B ≤ d)
    (close : |t - u| ≤ 2 * w ^ (B + a + 1)) (eq : g = t / d) :
    |g - u / d| ≤ 2 * w ^ a := by
  have hd := (pow_pos pos B).trans_le low
  rw [eq, ← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  refine close.trans ?_
  calc
    _ = 2 * w ^ a * (w ^ B * w) := by rw [pow_succ, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (pow_nonneg pos.le _) small).trans low) (by positivity)

theorem ordinary_inverse_quotient (pos : 0 < w) (small : w ≤ 1 / 8) (low : w ^ B ≤ d)
    (close : |t - u| ≤ 2 * w ^ (B + a + 1)) (eq : g * t = d) (unit : |g| ≤ 2) :
    |g - d / u| ≤ 16 * w ^ a := by
  have hd := (pow_pos pos B).trans_le low
  have h₁ : w ^ B ≤ 2 * |t| := by
    refine low.trans ?_
    rw [← abs_of_pos hd, ← eq, abs_mul]
    exact mul_le_mul_of_nonneg_right unit (abs_nonneg _)
  have pay : w ^ (B + a + 1) ≤ w ^ B * (1 / 8) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_of_le_one pos.le (by linarith) (Nat.le_add_right B a)) small
      pos.le (pow_nonneg pos.le _)
  have lower : w ^ B ≤ 4 * |u| := by linarith [abs_sub_abs_le_abs_sub t u]
  have hu : 0 < |u| := by linarith [pow_pos pos B]
  rw [← mul_div_cancel_right₀ g (abs_pos.mp hu), ← sub_div, abs_div, div_le_iff₀ hu, ← eq,
    ← mul_sub, abs_mul, abs_sub_comm u]
  refine (mul_le_mul unit close (abs_nonneg _) (by norm_num)).trans ?_
  calc
    _ ≤ 2 * (2 * w ^ (B + a)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le (by linarith)
          (Nat.le_succ (B + a))) (by norm_num)) (by norm_num)
    _ = 4 * w ^ a * w ^ B := by rw [pow_add]; ring
    _ ≤ 4 * w ^ a * (4 * |u|) := mul_le_mul_of_nonneg_left lower (by positivity)
    _ = _ := by ring

#print axioms ordinary_quotient
#print axioms ordinary_inverse_quotient

end Hilbert16.CleanRoom
