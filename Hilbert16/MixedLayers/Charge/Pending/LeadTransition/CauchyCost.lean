import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.VerticalGain
/-! # Absorbing the Cauchy factor in the leading real buffer -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.OneRateLayers

/-- A fixed affine function of the reference logarithm costs at most half of the real
leading buffer after a fixed threshold. -/
theorem exists_affine_half_buffer (A c C : ℝ) (hC : 0 < C) :
    ∃ f₀ : ℝ, 1 ≤ f₀ ∧ ∀ f, f₀ ≤ f → ∀ s : ℝ,
      Real.exp f / (C * (1 + f) ^ 5) ≤ s → A + c * f ≤ s / 2 := by
  let B := 2 * (|A| + |c| + 1)
  obtain ⟨f₀, hf₀, hgain⟩ := exists_polynomial_gain_threshold 1 C zero_lt_one hC 6 B
  refine ⟨f₀, hf₀, ?_⟩
  intro f hf s hs
  have hfpos : 0 < 1 + f := by linarith [hf₀.trans hf]
  have hB : B * (1 + f) ≤ Real.exp f / (C * (1 + f) ^ 5) := by
    apply (le_div_iff₀ (mul_pos hC (pow_pos hfpos 5))).mpr
    have h := (le_div_iff₀ (mul_pos hC (pow_pos hfpos 6))).mp (hgain f hf)
    simp only [one_mul] at h
    convert h using 1 <;> ring
  have hA : A ≤ |A| := le_abs_self _
  have hc : c * f ≤ |c| * f :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [hf₀.trans hf])
  have hAs : 0 ≤ |A| := abs_nonneg _
  have hAf := mul_nonneg hAs (show 0 ≤ f by linarith [hf₀.trans hf])
  have hcs : 0 ≤ |c| := abs_nonneg _
  have htotal := hB.trans hs
  dsimp only [B] at htotal
  nlinarith

/-- The largest Cauchy factor of an explicit motion ball is exponential in an affine
function of the reference logarithm. -/
theorem cauchy_power_eq_exp (m N : ℕ) (ε C f : ℝ) (hε : 0 < ε) (hC : 1 ≤ C) :
    (((N : ℝ) + 1) / (ε / (C * Real.exp (f + 1)) ^ (m + 1))) ^ N =
      Real.exp ((N : ℝ) * Real.log ((N : ℝ) + 1) - (N : ℝ) * Real.log ε +
        (N : ℝ) * ((m : ℝ) + 1) * (Real.log C + 1) +
        (N : ℝ) * ((m : ℝ) + 1) * f) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hden : 0 < (C * Real.exp (f + 1)) ^ (m + 1) := by positivity
  have hr : 0 < ε / (C * Real.exp (f + 1)) ^ (m + 1) := div_pos hε hden
  have hbase : 0 < ((N : ℝ) + 1) / (ε / (C * Real.exp (f + 1)) ^ (m + 1)) :=
    div_pos (by positivity) hr
  rw [← Real.exp_log hbase, ← Real.exp_nat_mul]
  congr 1
  rw [Real.log_div (by positivity) hr.ne', Real.log_div hε.ne' hden.ne', Real.log_pow,
    Real.log_mul hCpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  push_cast
  ring

/-- Half a real buffer pays for every Cauchy factor up to a fixed derivative order. -/
theorem cauchy_cost_le_half_buffer (m N n : ℕ) (ε C f s : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 1 ≤ C) (hf : 1 ≤ f) (hn : n ≤ N)
    (hpay : (N : ℝ) * Real.log ((N : ℝ) + 1) - (N : ℝ) * Real.log ε +
      (N : ℝ) * ((m : ℝ) + 1) * (Real.log C + 1) +
      (N : ℝ) * ((m : ℝ) + 1) * f ≤ s / 2) :
    1 / ((ε / (C * Real.exp (f + 1)) ^ (m + 1)) / ((n : ℝ) + 1)) ^ n ≤ Real.exp (s / 2) := by
  let r := ε / (C * Real.exp (f + 1)) ^ (m + 1)
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hr : 0 < r := div_pos hε (by positivity)
  have hW : 1 ≤ Real.exp (f + 1) := by
    have h := Real.exp_le_exp.mpr (show 0 ≤ f + 1 by linarith)
    simpa only [Real.exp_zero] using h
  have hr1 : r ≤ 1 :=
    (div_le_self hε.le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC hW))).trans hε1
  have hbase1 : 1 ≤ ((N : ℝ) + 1) / r := by
    rw [one_le_div hr]
    exact hr1.trans (le_add_of_nonneg_left (Nat.cast_nonneg N))
  have hbase : ((n : ℝ) + 1) / r ≤ ((N : ℝ) + 1) / r :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hn 1) hr.le
  calc
    1 / (r / ((n : ℝ) + 1)) ^ n = (((n : ℝ) + 1) / r) ^ n := by
      rw [one_div, ← inv_pow, inv_div]
    _ ≤ (((N : ℝ) + 1) / r) ^ n := pow_le_pow_left₀ (by positivity) hbase n
    _ ≤ (((N : ℝ) + 1) / r) ^ N := pow_le_pow_right₀ hbase1 hn
    _ = _ := cauchy_power_eq_exp m N ε C f hε hC
    _ ≤ Real.exp (s / 2) := Real.exp_le_exp.mpr hpay

end Hilbert16.MixedLayers.ChargeLeadTransition
