import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!
# Affine functions of a large logarithm are absorbed by an exponential buffer
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter

/- Proof sketch. Choose `T₀ ≥ 1` with `P * L ^ 6 ≤ Real.exp L` for `L ≥ T₀` (`Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero` or `Real.add_pow_le_pow_mul_pow_of_sq_le_sq`-free route: `Real.pow_div_factorial_le_exp`-style bound `L^7/7! ≤ exp L`, so `T₀ := max 1 (P * 7!)` works). For `L ≥ T₀ ≥ 1` and `s ≤ 4`: `Real.rpow L (s + 1) ≤ L ^ 5` (`Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_natCast`), so `G ≥ exp L / (P L^5) ≥ L ≥ 1`. Take `K₀ := |A| + |c|`: `A + c L ≤ (|A| + |c|) L ≤ K₀ G`. -/
/-- For a buffer `G ≥ e^L / (P L^{s+1})` with `s ≤ 4`, any `A + c L` is at most `K₀ G` once `L` is large. -/
theorem exists_log_absorb (A c P : ℝ) (hP : 0 < P) :
    ∃ T₀ K₀ : ℝ, 1 ≤ T₀ ∧ 0 ≤ K₀ ∧ ∀ L G s : ℝ, T₀ ≤ L → s ≤ 4 →
      Real.exp L / (P * Real.rpow L (s + 1)) ≤ G → A + c * L ≤ K₀ * G := by
  refine ⟨max 1 (P * (Nat.factorial 7 : ℝ)), |A| + |c|, le_max_left _ _, by positivity, ?_⟩
  intro L G s hL hs hG
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_left _ _) hL
  have hLP : P * (Nat.factorial 7 : ℝ) ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : 0 < L := by linarith
  -- `P * L ^ 6 ≤ exp L` for `L ≥ T₀`, from `L ^ 7 / 7! ≤ exp L`.
  have hexp : P * L ^ 6 ≤ Real.exp L := by
    have h1 : L ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp L :=
      Real.pow_div_factorial_le_exp L hL0.le 7
    have hF : (0 : ℝ) < (Nat.factorial 7 : ℝ) := by
      exact_mod_cast Nat.factorial_pos 7
    have h2 : P * L ^ 6 * (Nat.factorial 7 : ℝ) ≤ L ^ 7 := by
      calc P * L ^ 6 * (Nat.factorial 7 : ℝ)
          = (P * (Nat.factorial 7 : ℝ)) * L ^ 6 := by ring
        _ ≤ L * L ^ 6 := mul_le_mul_of_nonneg_right hLP (by positivity)
        _ = L ^ 7 := by ring
    have h3 : P * L ^ 6 ≤ L ^ 7 / (Nat.factorial 7 : ℝ) := (le_div_iff₀ hF).mpr h2
    exact le_trans h3 h1
  -- `rpow L (s + 1) ≤ L ^ 5` for `s ≤ 4` and `L ≥ 1`.
  have hr : Real.rpow L (s + 1) ≤ L ^ 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 (show s + 1 ≤ (5 : ℝ) by linarith)
    have h5 : L ^ (5 : ℝ) = L ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h.trans_eq h5
  have hQ : 0 < Real.rpow L (s + 1) := Real.rpow_pos_of_pos hL0 _
  have hPQ : 0 < P * Real.rpow L (s + 1) := mul_pos hP hQ
  have hG' : Real.exp L ≤ G * (P * Real.rpow L (s + 1)) :=
    (div_le_iff₀ hPQ).mp hG
  have hG0 : 0 ≤ G := le_trans (div_nonneg (Real.exp_pos L).le hPQ.le) hG
  have hGR : G * (P * Real.rpow L (s + 1)) ≤ G * (P * L ^ 5) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hP.le) hG0
  have hPL5 : 0 < P * L ^ 5 := mul_pos hP (pow_pos hL0 5)
  have hLG : L ≤ G := by
    refine le_of_mul_le_mul_right ?_ hPL5
    calc L * (P * L ^ 5) = P * L ^ 6 := by ring
      _ ≤ Real.exp L := hexp
      _ ≤ G * (P * Real.rpow L (s + 1)) := hG'
      _ ≤ G * (P * L ^ 5) := hGR
  have hA : A ≤ |A| * L :=
    le_trans (le_abs_self A) (le_mul_of_one_le_right (abs_nonneg A) hL1)
  have hc' : c * L ≤ |c| * L := mul_le_mul_of_nonneg_right (le_abs_self c) hL0.le
  have hK : 0 ≤ |A| + |c| := by positivity
  calc A + c * L ≤ |A| * L + |c| * L := add_le_add hA hc'
    _ = (|A| + |c|) * L := by ring
    _ ≤ (|A| + |c|) * G := mul_le_mul_of_nonneg_left hLG hK

end Hilbert16.OneRateLayers
