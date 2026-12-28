import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
/-! # An exponential is below every optimal Gevrey truncation size -/

noncomputable section

namespace Hilbert16.AdditiveA

private lemma gevrey_rate_bound {b c t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (htc : t ≤ c) (hc : c ≤ b ^ 2 / 4) :
    t * Real.log (Real.exp 1 / t) ≤ b := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hz : 0 < 1 / Real.sqrt t := div_pos one_pos hs
  have hpow : (1 / Real.sqrt t) ^ 2 = 1 / t := by
    rw [div_pow, one_pow, Real.sq_sqrt ht.le]
  have hlogpow : Real.log (1 / t) = 2 * Real.log (1 / Real.sqrt t) := by
    rw [← hpow, Real.log_pow]
    norm_num
  have hlog : Real.log (1 / t) ≤ 2 * (1 / Real.sqrt t - 1) := by
    rw [hlogpow]
    have h := Real.log_le_sub_one_of_pos hz
    linarith
  have hlogratio : Real.log (Real.exp 1 / t) = 1 + Real.log (1 / t) := by
    rw [Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt ht), Real.log_exp]
    have hdiv : (1 : ℝ) / t = t⁻¹ := by simp
    rw [hdiv, Real.log_inv]
    ring
  have hsquare : Real.sqrt t * Real.sqrt t = t := by
    nlinarith [Real.sq_sqrt ht.le]
  have hrate : t * Real.log (Real.exp 1 / t) ≤ 2 * Real.sqrt t - t := by
    rw [hlogratio]
    calc
      t * (1 + Real.log (1 / t)) = t * Real.log (1 / t) + t := by ring
      _ ≤ t * (2 * (1 / Real.sqrt t - 1)) + t :=
        by nlinarith [mul_le_mul_of_nonneg_left hlog ht.le]
      _ = 2 * Real.sqrt t - t := by
        field_simp [ne_of_gt hs]
        nlinarith
  have hc0 : 0 ≤ c := le_trans ht.le htc
  have hroot : Real.sqrt c ≤ b / 2 := by
    have hsq : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc0
    nlinarith
  calc
    t * Real.log (Real.exp 1 / t) ≤ 2 * Real.sqrt t - t := hrate
    _ ≤ 2 * Real.sqrt t := by linarith [ht.le]
    _ ≤ 2 * Real.sqrt c :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htc) (by norm_num)
    _ ≤ b := by linarith

/- Proof sketch. Take `K = 1` and `c = min 1 (b ^ 2 / 4)`. For `J ≤ c x`, `J ! ≥ (J / e) ^ J`
(`Nat.factorial` vs `Real.exp`: `J ^ J / J ! ≤ exp J`, e.g. `Real.pow_div_factorial_le_exp`),
so `J! x ^ (-J) ≥ (t / e) ^ J` with `t = J / x ∈ (0, c]`, i.e. `≥ exp (-x · t log (e / t))`.
The function `t ↦ t log (e / t) = t (1 + log (1/t))` is increasing on `(0, 1]` and at `t = c`
is at most `c + √c ≤ 2 √c ≤ b` (`log y ≤ √y` for `y ≥ 1`, or `Real.log_le_sub_one_of_pos`
applied to `√(1/c)`). Hence `exp (-b x) ≤ exp (-x t log (e/t)) ≤ J! x ^ (-J)`. -/
/-- For every positive rate `b` there are `c > 0` and `K ≥ 1` such that
`exp (-b x) ≤ K ^ (J+1) J! x ^ (-J)` whenever `1 ≤ J ≤ c x`. -/
theorem exp_le_gevrey_of_le {b : ℝ} (hb : 0 < b) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ (x : ℝ) (J : ℕ), 0 < x → 1 ≤ J → (J : ℝ) ≤ c * x →
      Real.exp (-(b * x)) ≤ K ^ (J + 1) * (J.factorial : ℝ) * x ^ (-(J : ℝ)) := by
  refine ⟨min 1 (b ^ 2 / 4), 1, ?_, le_rfl, ?_⟩
  · exact lt_min (by norm_num) (by positivity)
  · intro x J hx hJ hJx
    have hJpos : 0 < (J : ℝ) := by exact_mod_cast hJ
    let t : ℝ := (J : ℝ) / x
    have ht : 0 < t := div_pos hJpos hx
    have htC : t ≤ min 1 (b ^ 2 / 4) := by
      apply (div_le_iff₀ hx).2
      simpa [mul_comm] using hJx
    have hrate := gevrey_rate_bound hb ht htC (min_le_right _ _)
    have hlogneg : Real.log (t / Real.exp 1) = -Real.log (Real.exp 1 / t) := by
      rw [Real.log_div (ne_of_gt ht) (ne_of_gt (Real.exp_pos 1)),
        Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt ht), Real.log_exp]
      ring
    have hJmul : (J : ℝ) = t * x := by
      dsimp [t]
      field_simp
    have harg : -(b * x) ≤ (J : ℝ) * Real.log (t / Real.exp 1) := by
      rw [hlogneg]
      have hrate' : (J : ℝ) * Real.log (Real.exp 1 / t) ≤ b * x := by
        calc
          (J : ℝ) * Real.log (Real.exp 1 / t) = x * (t * Real.log (Real.exp 1 / t)) := by
            rw [hJmul]
            ring
          _ ≤ x * b := mul_le_mul_of_nonneg_left hrate hx.le
          _ = b * x := by ring
      nlinarith
    have hexpPow : Real.exp ((J : ℝ) * Real.log (t / Real.exp 1)) =
        (t / Real.exp 1) ^ J := by
      rw [Real.exp_nat_mul, Real.exp_log]
      positivity
    have hExp : Real.exp (-(b * x)) ≤ (t / Real.exp 1) ^ J :=
      (Real.exp_le_exp.mpr harg).trans_eq hexpPow
    have hExpNat : Real.exp (J : ℝ) = Real.exp 1 ^ J := by
      rw [show (J : ℝ) = (J : ℝ) * 1 by ring, Real.exp_nat_mul]
    have hseries : ((J : ℝ) ^ J / (J.factorial : ℝ)) ≤ Real.exp 1 ^ J := by
      calc
        (J : ℝ) ^ J / (J.factorial : ℝ) ≤ Real.exp (J : ℝ) :=
          Real.pow_div_factorial_le_exp (J : ℝ) (le_of_lt hJpos) J
        _ = Real.exp 1 ^ J := hExpNat
    have hpower : (J : ℝ) ^ J ≤ Real.exp 1 ^ J * (J.factorial : ℝ) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < (J.factorial : ℝ))).1 hseries
    have hfactorial : ((J : ℝ) / Real.exp 1) ^ J ≤ (J.factorial : ℝ) := by
      rw [div_pow]
      apply (div_le_iff₀ (pow_pos (Real.exp_pos 1) J)).2
      nlinarith [hpower]
    have hfactorialX : (t / Real.exp 1) ^ J ≤
        (J.factorial : ℝ) * x ^ (-(J : ℝ)) := by
      have hrew : t / Real.exp 1 = ((J : ℝ) / Real.exp 1) / x := by
        dsimp [t]
        ring
      rw [hrew, div_pow, Real.rpow_neg hx.le, Real.rpow_natCast, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hfactorial (inv_nonneg.mpr (pow_nonneg hx.le _))
    simpa using hExp.trans hfactorialX

end Hilbert16.AdditiveA
