import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! # The slack of the first band below the real ray

Below the real ray the first band is read to a depth of three times its slack. When the slack is small against a
constant fixed by the bound of the gaps and the power of the height, the power of every height of that depth is at
most the square of an eighth of the slack.
Source: `02-flags.tex:581–697`; `03-separation.tex:114–147,276–277`; `04-calculus.tex:675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

/-- The size of the slack of the first band against the bound of the gaps and the power of the height. -/
def firstSlackSize (B : ℝ) (T : ℕ) : ℝ := min 1 (1 / (64 * (B + 1) * 3 ^ (T - 1)))

theorem firstSlackSize_pos {B : ℝ} (B0 : 0 ≤ B) (T : ℕ) : 0 < firstSlackSize B T := by
  unfold firstSlackSize
  exact lt_min one_pos (by positivity)

/-- A height at most three slacks deep has a power at most the square of an eighth of the slack. -/
theorem power_le_firstSlack {B σ t : ℝ} {T : ℕ} (B0 : 0 ≤ B) (hT : 4 ≤ T) (σ0 : 0 ≤ σ)
    (σle : σ ≤ firstSlackSize B T) (ht : |t| ≤ 3 * σ) : B * |t| ^ (T - 1) ≤ (σ / 8) ^ 2 := by
  have one : σ ≤ 1 := σle.trans (min_le_left _ _)
  have small : σ ≤ 1 / (64 * (B + 1) * 3 ^ (T - 1)) := σle.trans (min_le_right _ _)
  have three : (0 : ℝ) < 3 ^ (T - 1) := by positivity
  have powT : |t| ^ (T - 1) ≤ (3 * σ) ^ (T - 1) := pow_le_pow_left₀ (abs_nonneg t) ht _
  have split : (3 * σ) ^ (T - 1) = 3 ^ (T - 1) * σ ^ (T - 3) * σ ^ 2 := by
    have e : T - 1 = (T - 3) + 2 := by omega
    rw [mul_pow, e, pow_add σ]
    ring
  have lowPow : σ ^ (T - 3) ≤ σ := by
    have h : σ ^ (T - 3) ≤ σ ^ 1 := pow_le_pow_of_le_one σ0 one (by omega)
    simpa using h
  have hB : B + 1 ≠ 0 := by positivity
  have key : 3 ^ (T - 1) * σ ^ (T - 3) ≤ 1 / (64 * (B + 1)) := by
    calc 3 ^ (T - 1) * σ ^ (T - 3) ≤ 3 ^ (T - 1) * (1 / (64 * (B + 1) * 3 ^ (T - 1))) :=
          mul_le_mul_of_nonneg_left (lowPow.trans small) three.le
      _ = 1 / (64 * (B + 1)) := by field_simp
  have Bfrac : B * (1 / (64 * (B + 1))) ≤ 1 / 64 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc B * |t| ^ (T - 1) ≤ B * (3 * σ) ^ (T - 1) := mul_le_mul_of_nonneg_left powT B0
    _ = B * (3 ^ (T - 1) * σ ^ (T - 3)) * σ ^ 2 := by rw [split]; ring
    _ ≤ B * (1 / (64 * (B + 1))) * σ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left key B0) (sq_nonneg σ)
    _ ≤ 1 / 64 * σ ^ 2 := mul_le_mul_of_nonneg_right Bfrac (sq_nonneg σ)
    _ = (σ / 8) ^ 2 := by ring

end Hilbert16.CleanRoom
