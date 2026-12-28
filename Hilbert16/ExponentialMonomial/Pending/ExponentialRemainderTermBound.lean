import Hilbert16.PacketCalculus.ExponentialTranslation
/-! # A small argument and small factors preserve the full Taylor order. -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest Set Filter
open scoped BigOperators Topology

variable {d : ℕ}

private theorem list_norm_prod_le_pow (values : List ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hvalues : ∀ a ∈ values, ‖a‖ ≤ δ) :
    ‖values.prod‖ ≤ δ ^ values.length := by
  induction values with
  | nil => simp
  | cons a values ih =>
    have ha : ‖a‖ ≤ δ := hvalues a (by simp)
    have htail : ∀ b ∈ values, ‖b‖ ≤ δ := by
      intro b hb
      exact hvalues b (by simp [hb])
    have hrec := ih htail
    rw [List.prod_cons, List.length_cons, norm_mul]
    calc
      ‖a‖ * ‖values.prod‖ ≤ δ * δ ^ values.length :=
        mul_le_mul ha hrec (norm_nonneg _) hδ
      _ = δ ^ (values.length + 1) := by rw [pow_succ]; ring

/-- The truncated exponent compensates for a list longer than the Taylor order. -/
private theorem exponentialRemainderTerm_power_bound (N length : ℕ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδ_one : δ ≤ 1) :
    δ ^ length * δ ^ (N - length) ≤ δ ^ N := by
  rw [← pow_add]
  by_cases hlength : length ≤ N
  · rw [Nat.add_sub_of_le hlength]
  · have hN : N ≤ length := Nat.le_of_lt (Nat.lt_of_not_ge hlength)
    rw [Nat.sub_eq_zero_of_le hN, Nat.add_zero]
    exact pow_le_pow_of_le_one hδ hδ_one hN

/-- A small argument and small factors preserve the full Taylor order.
Use the scalar exponentialTaylor_remainder, bound the finite product by
δ ^ values.length, and combine powers. Nat subtraction is truncated: when
values.length > N, use δ ≤ 1 to decrease the exponent back to N.
Source: 04-calculus.tex:299–313,325–346. -/
theorem exponentialRemainderTerm_bound (N : ℕ) (c z : ℂ) (values : List ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδ_one : δ ≤ 1) (hz : ‖z‖ ≤ δ)
    (hvalues : ∀ a ∈ values, ‖a‖ ≤ δ) :
    ‖c * values.prod * (Complex.exp z - exponentialTaylor (N - values.length) z)‖ ≤
      ‖c‖ * δ ^ N * Real.exp δ := by
  have hprod : ‖values.prod‖ ≤ δ ^ values.length :=
    list_norm_prod_le_pow values δ hδ hvalues
  have hrem := exponentialTaylor_remainder (N - values.length) z
  have hzpow : ‖z‖ ^ (N - values.length) ≤ δ ^ (N - values.length) :=
    pow_le_pow_left₀ (norm_nonneg z) hz _
  have hexp : Real.exp ‖z‖ ≤ Real.exp δ := Real.exp_le_exp.mpr hz
  have htail : ‖z‖ ^ (N - values.length) * Real.exp ‖z‖ ≤
      δ ^ (N - values.length) * Real.exp δ :=
    mul_le_mul hzpow hexp (by positivity) (by positivity)
  have hpow := exponentialRemainderTerm_power_bound N values.length δ hδ hδ_one
  rw [norm_mul, norm_mul]
  calc
    ‖c‖ * ‖values.prod‖ * ‖Complex.exp z - exponentialTaylor (N - values.length) z‖ =
        ‖c‖ * (‖values.prod‖ * ‖Complex.exp z - exponentialTaylor (N - values.length) z‖) := by
      ring
    _ ≤
        ‖c‖ * (δ ^ values.length *
          (‖z‖ ^ (N - values.length) * Real.exp ‖z‖)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hprod hrem (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ ≤ ‖c‖ * (δ ^ values.length *
          (δ ^ (N - values.length) * Real.exp δ)) := by
      gcongr
    _ = ‖c‖ * ((δ ^ values.length * δ ^ (N - values.length)) * Real.exp δ) := by
      ring
    _ ≤ ‖c‖ * (δ ^ N * Real.exp δ) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)) (norm_nonneg _)
    _ = ‖c‖ * δ ^ N * Real.exp δ := by ring

end Hilbert16.ExponentialMonomial
