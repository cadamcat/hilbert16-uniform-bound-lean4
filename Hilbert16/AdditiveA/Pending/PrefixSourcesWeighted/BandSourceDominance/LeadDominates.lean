import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!
# An exponential over a bounded polynomial power dominates the identity
-/

namespace Hilbert16.AdditiveA

/-- For a positive coefficient `c` and a bound `B` on the powers, `x ≤ (c/4) e^x / (1 + x)^(b+1)`
for all `b ≤ B` from some threshold `X₀ ≥ 1` on.

Proof sketch. For `x ≥ 1` and `b ≤ B`: `1 ≤ 1 + x ≤ 2x`, so `(1 + x) ^ (b + 1) ≤ (2x) ^ (B + 1)`
(`pow_le_pow_left₀`, `pow_le_pow_right₀`). `Real.pow_div_factorial_le_exp x _ (B + 3)` gives
`x ^ (B + 3) ≤ (B + 3)! e^x`. Hence `(c/4) e^x / (1 + x)^(b+1) ≥ c x ^ (B+3) / (4 (B+3)! 2^(B+1) x^(B+1))
= x * (c x / (4 (B+3)! 2^(B+1)))`, which is `≥ x` once `x ≥ X₀ := max 1 (4 (B+3)! 2^(B+1) / c)`
(`le_div_iff₀`, `pow_add`). -/
theorem band_le_exp_div_pow (c : ℝ) (hc : 0 < c) (B : ℕ) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ b : ℕ, b ≤ B →
      x ≤ c / 4 * Real.exp x / (1 + x) ^ (b + 1) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((B + 3).factorial : ℝ) * 2 ^ (B + 1) := ⟨_, rfl⟩
  refine ⟨max 1 (4 * K / c), le_max_left _ _, ?_⟩
  intro x hx b hb
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hxc : 4 * K ≤ c * x := by
    have h1 : 4 * K / c ≤ x := le_trans (le_max_right _ _) hx
    have h2 := (div_le_iff₀ hc).mp h1
    linarith
  have hpos : 0 < (1 + x) ^ (b + 1) := pow_pos (by linarith) _
  have hpow1 : (1 + x) ^ (b + 1) ≤ (1 + x) ^ (B + 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hpow2 : (1 + x) ^ (B + 1) ≤ (2 * x) ^ (B + 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hpow3 : (2 * x) ^ (B + 1) = 2 ^ (B + 1) * x ^ (B + 1) := mul_pow 2 x (B + 1)
  have hfac : x ^ (B + 3) ≤ Real.exp x * ((B + 3).factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp x hx0.le (B + 3)
    rwa [div_le_iff₀ (by positivity)] at h
  have hA : x * (1 + x) ^ (b + 1) ≤ 2 ^ (B + 1) * x ^ (B + 2) := by
    calc x * (1 + x) ^ (b + 1) ≤ x * (2 ^ (B + 1) * x ^ (B + 1)) :=
          mul_le_mul_of_nonneg_left (hpow1.trans (hpow2.trans hpow3.le)) hx0.le
      _ = 2 ^ (B + 1) * x ^ (B + 2) := by ring
  have hB : x * (2 ^ (B + 1) * x ^ (B + 2)) ≤ x * (c / 4 * Real.exp x) := by
    calc x * (2 ^ (B + 1) * x ^ (B + 2)) = 2 ^ (B + 1) * x ^ (B + 3) := by ring
      _ ≤ 2 ^ (B + 1) * (Real.exp x * ((B + 3).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = K * Real.exp x := by rw [hK]; ring
      _ ≤ c / 4 * x * Real.exp x :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos x).le
      _ = x * (c / 4 * Real.exp x) := by ring
  have hP : 2 ^ (B + 1) * x ^ (B + 2) ≤ c / 4 * Real.exp x :=
    le_of_mul_le_mul_left hB hx0
  rw [le_div_iff₀ hpos]
  exact hA.trans hP

end Hilbert16.AdditiveA
