import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # Powers of a ratio against an exponential of the difference -/

noncomputable section

namespace Hilbert16.AdditiveA

/- Proof sketch. For `1 ≤ a ≤ b`, `b / a = 1 + (b - a) / a ≤ 1 + (b - a)`, so
`(b / a) ^ C ≤ (1 + x) ^ C` with `x = b - a ≥ 0` (`Real.rpow_le_rpow`). The function
`x ↦ (1 + x) ^ C * exp (-(3/4) x)` tends to zero at infinity
(`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero` after the shift `y = 1 + x`), hence is bounded
on `[0, ∞)` (continuous, eventually `≤ 1`; compactness of `[0, X]`). Alternatively use the
explicit bound `C log (1 + x) ≤ (3/4) x + C log (1 + 4 C / 3)`. Take `M C` as one plus that bound
(or `1` when `C = 0`); choose it as a function with `Classical.choose`. -/
/-- A power of the ratio of two moduli at least one is absorbed by an
exponential of three quarters of their difference. -/
theorem exists_ratio_rpow_le_exp :
    ∃ M : ℝ → ℝ, ∀ C : ℝ, 0 ≤ C → 1 ≤ M C ∧ ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      (b / a) ^ C ≤ M C * Real.exp (3 / 4 * (b - a)) := by
  let M : ℝ → ℝ := fun C => Real.exp (C * Real.log (1 + 4 * C / 3))
  refine ⟨M, ?_⟩
  intro C hC
  constructor
  · change 1 ≤ Real.exp (C * Real.log (1 + 4 * C / 3))
    have hlog : 0 ≤ Real.log (1 + 4 * C / 3) :=
      Real.log_nonneg (by nlinarith [hC])
    calc
      1 = Real.exp 0 := by simp
      _ ≤ Real.exp (C * Real.log (1 + 4 * C / 3)) :=
        Real.exp_le_exp.mpr (mul_nonneg hC hlog)
  intro a b ha hab
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hd : 0 ≤ b - a := sub_nonneg.mpr hab
  have hratio : b / a ≤ 1 + (b - a) := by
    have heq : b / a = 1 + (b - a) / a := by
      field_simp [ne_of_gt ha_pos]
      ring
    rw [heq]
    have hdiv : (b - a) / a ≤ b - a := by
      apply (div_le_iff₀ ha_pos).2
      nlinarith [mul_nonneg hd (sub_nonneg.mpr ha)]
    calc
      1 + (b - a) / a = (b - a) / a + 1 := by ring
      _ ≤ (b - a) + 1 := add_le_add hdiv le_rfl
      _ = 1 + (b - a) := by ring
  have hbase_pos : 0 < 1 + (b - a) := by linarith
  have hratio_pow : (b / a) ^ C ≤ (1 + (b - a)) ^ C :=
    Real.rpow_le_rpow (le_of_lt (div_pos hb_pos ha_pos)) hratio hC
  let K : ℝ := 4 * C / 3
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hKden_pos : 0 < 1 + K := by linarith
  have hratio_log_pos : 0 < (1 + (b - a)) / (1 + K) :=
    div_pos hbase_pos hKden_pos
  have hlog_tangent :
      Real.log (1 + (b - a)) ≤ Real.log (1 + K) + ((b - a) - K) / (1 + K) := by
    have hlog := Real.log_le_sub_one_of_pos hratio_log_pos
    rw [Real.log_div (ne_of_gt hbase_pos) (ne_of_gt hKden_pos)] at hlog
    have heq : (1 + (b - a)) / (1 + K) - 1 = ((b - a) - K) / (1 + K) := by
      field_simp [ne_of_gt hKden_pos]
      ring
    rw [heq] at hlog
    linarith
  have hcoef : C / (1 + K) ≤ 3 / 4 := by
    rw [div_le_iff₀ hKden_pos]
    dsimp [K]
    nlinarith
  have hfrac : C * ((b - a - K) / (1 + K)) ≤ 3 / 4 * (b - a) := by
    calc
      C * ((b - a - K) / (1 + K)) = C / (1 + K) * (b - a) - C * K / (1 + K) := by
        field_simp [ne_of_gt hKden_pos]
      _ ≤ C / (1 + K) * (b - a) := by
        have hnonneg : 0 ≤ C * K / (1 + K) :=
          div_nonneg (mul_nonneg hC hK) (le_of_lt hKden_pos)
        linarith
      _ ≤ 3 / 4 * (b - a) := mul_le_mul_of_nonneg_right hcoef hd
  have hexponent :
      C * Real.log (1 + (b - a)) ≤ C * Real.log (1 + K) + 3 / 4 * (b - a) := by
    calc
      C * Real.log (1 + (b - a)) ≤
          C * (Real.log (1 + K) + ((b - a) - K) / (1 + K)) :=
        mul_le_mul_of_nonneg_left hlog_tangent hC
      _ = C * Real.log (1 + K) + C * ((b - a - K) / (1 + K)) := by ring
      _ ≤ C * Real.log (1 + K) + 3 / 4 * (b - a) :=
        by linarith [hfrac]
  have hpow_bound :
      (1 + (b - a)) ^ C ≤
        Real.exp (C * Real.log (1 + K)) * Real.exp (3 / 4 * (b - a)) := by
    rw [Real.rpow_def_of_pos hbase_pos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simpa [mul_comm] using hexponent
  calc
    (b / a) ^ C ≤ (1 + (b - a)) ^ C := hratio_pow
    _ ≤ Real.exp (C * Real.log (1 + K)) * Real.exp (3 / 4 * (b - a)) := hpow_bound
    _ = M C * Real.exp (3 / 4 * (b - a)) := by simp [M, K]

end Hilbert16.AdditiveA
