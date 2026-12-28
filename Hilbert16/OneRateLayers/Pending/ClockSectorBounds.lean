import Hilbert16.OneRateLayers.PassageSetup
/-!
# Clocks with a large real part lie in the passage sector
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter

/-- The ratio `exp x / (1 + x) ^ p` dominates a fixed multiple of `x ^ 2` for `x ≥ 1`:
the exponential dominates `x ^ (p + 2) / (p + 2)!`, and `(1 + x) ^ p ≤ 2 ^ p x ^ p`. -/
private theorem exists_quadratic_lower_bound (a : ℝ) (ha : 0 < a) (p : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ x : ℝ, 1 ≤ x → α * x ^ 2 ≤ a * Real.exp x / (1 + x) ^ p := by
  refine ⟨a / ((Nat.factorial (p + 2) : ℝ) * 2 ^ p), by positivity, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := by linarith
  have hF : 0 < (Nat.factorial (p + 2) : ℝ) * 2 ^ p := by positivity
  have hD : 0 < (1 + x) ^ p := by positivity
  have hE : x ^ (p + 2) / (Nat.factorial (p + 2) : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx0 (p + 2)
  have hE' : x ^ (p + 2) ≤ Real.exp x * (Nat.factorial (p + 2) : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hE
    exact hE
  have hD' : (1 + x) ^ p ≤ 2 ^ p * x ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) p
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hF hD]
  have h1 : x ^ 2 * (1 + x) ^ p ≤ x ^ 2 * (2 ^ p * x ^ p) :=
    mul_le_mul_of_nonneg_left hD' (sq_nonneg x)
  have h2 : x ^ 2 * (2 ^ p * x ^ p) = x ^ (p + 2) * 2 ^ p := by ring
  have h3 : x ^ (p + 2) * 2 ^ p ≤ Real.exp x * (Nat.factorial (p + 2) : ℝ) * 2 ^ p :=
    mul_le_mul_of_nonneg_right hE' (by positivity)
  calc a * x ^ 2 * (1 + x) ^ p = a * (x ^ 2 * (1 + x) ^ p) := by ring
    _ ≤ a * (x ^ 2 * (2 ^ p * x ^ p)) := mul_le_mul_of_nonneg_left h1 ha.le
    _ = a * (x ^ (p + 2) * 2 ^ p) := by rw [h2]
    _ ≤ a * (Real.exp x * (Nat.factorial (p + 2) : ℝ) * 2 ^ p) :=
        mul_le_mul_of_nonneg_left h3 ha.le
    _ = a * Real.exp x * ((Nat.factorial (p + 2) : ℝ) * 2 ^ p) := by ring

/- Proof sketch. `a * exp x / (1 + x) ^ p - K` grows faster than any affine function of `x` (`Real.tendsto_exp_div_pow_atTop` after `(1 + x) ^ p ≤ (2 x) ^ p` for `x ≥ 1`). Choose `T₀ ≥ 1` with `a * exp x / (1 + x) ^ p - K > max threshold (|slope| * (x + Real.log (|b| + |K| + 1)) + 1)` for `x ≥ T₀` (eventually from `atTop`). Then `threshold < q.re`; and `q.re > 0` so `q ≠ 0`, `‖q‖ ≥ q.re > 0`. If `slope ≤ 0`: `slope * log ‖q‖ ≤ 0 < q.re` since `log ‖q‖ ≥ log q.re ≥ 0` once `q.re ≥ 1`. If `0 < slope`: `log ‖q‖ ≤ log ((|b| + |K| + 1) * exp x) = x + log (|b| + |K| + 1)` (`Real.log_le_log`, `‖q‖ ≤ b exp x + K ≤ (|b| + |K| + 1) exp x` for `x ≥ 0`). -/
/-- A complex clock whose real part exceeds a fixed fraction of `e^x / (1 + x)^p` up to a constant and whose modulus is at most a constant times `e^x` lies in the passage sector once `x` is large. -/
theorem clockSector_of_bounds (a b K threshold slope : ℝ) (p : ℕ) (ha : 0 < a) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ x : ℝ, T₀ ≤ x → ∀ q : ℂ,
      a * Real.exp x / (1 + x) ^ p - K ≤ q.re → ‖q‖ ≤ b * Real.exp x + K →
        q ∈ Hilbert16.OneRateLayers.clockSector threshold slope := by
  obtain ⟨α, hα, hlow⟩ := exists_quadratic_lower_bound a ha p
  have hLpos : 1 ≤ |b| + |K| + 1 := by linarith [abs_nonneg b, abs_nonneg K]
  have hL : 0 ≤ Real.log (|b| + |K| + 1) := Real.log_nonneg hLpos
  -- `C` collects the constant part of the threshold inequality.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = |K| + (|threshold| + 1) +
      |slope| * Real.log (|b| + |K| + 1) + |slope| := ⟨_, rfl⟩
  refine ⟨max 1 (C / α + 1), le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro x hx q hq hnorm
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxT : C / α + 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  -- The lower bound `R x := a e^x/(1+x)^p - K` dominates `|threshold| + 1 + |slope| (x + L)`.
  have hCx : C < α * x := by
    have h1 : C / α < x := by linarith
    have h2 := (div_lt_iff₀ hα).mp h1
    linarith [mul_comm x α]
  have hxx : C * x < α * x * x := mul_lt_mul_of_pos_right hCx (by linarith)
  have hsplit : C * x = (|K| + (|threshold| + 1) + |slope| * Real.log (|b| + |K| + 1)) * x
      + |slope| * x := by
    rw [hC]; ring
  have hpos : 0 ≤ |K| + (|threshold| + 1) + |slope| * Real.log (|b| + |K| + 1) := by
    have := mul_nonneg (abs_nonneg slope) hL
    linarith [abs_nonneg K, abs_nonneg threshold]
  have hmono : |K| + (|threshold| + 1) + |slope| * Real.log (|b| + |K| + 1) ≤
      (|K| + (|threshold| + 1) + |slope| * Real.log (|b| + |K| + 1)) * x :=
    le_mul_of_one_le_right hpos hx1
  have hsq : α * x * x = α * x ^ 2 := by ring
  have hsl : |slope| * (x + Real.log (|b| + |K| + 1)) =
      |slope| * x + |slope| * Real.log (|b| + |K| + 1) := by ring
  have hKle : K ≤ |K| := le_abs_self K
  have hkey : |threshold| + 1 + |slope| * (x + Real.log (|b| + |K| + 1)) < α * x ^ 2 - K := by
    linarith
  have hRx : |threshold| + 1 + |slope| * (x + Real.log (|b| + |K| + 1)) <
      a * Real.exp x / (1 + x) ^ p - K := by
    linarith [hlow x hx1]
  have hsx : 0 ≤ |slope| * (x + Real.log (|b| + |K| + 1)) :=
    mul_nonneg (abs_nonneg slope) (by linarith)
  have hthr_abs : threshold ≤ |threshold| := le_abs_self threshold
  have hq_re : threshold < q.re := by linarith
  have hq1 : 1 ≤ q.re := by linarith [abs_nonneg threshold]
  have hqnorm : 1 ≤ ‖q‖ := le_trans hq1 (Complex.re_le_norm q)
  have hlog0 : 0 ≤ Real.log ‖q‖ := Real.log_nonneg hqnorm
  -- `‖q‖ ≤ (|b| + |K| + 1) e^x`, using `e^x ≥ 1`.
  have hexp1 : 1 ≤ Real.exp x := Real.one_le_exp hx0
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hb1 : b * Real.exp x ≤ |b| * Real.exp x :=
    mul_le_mul_of_nonneg_right (le_abs_self b) hexp_pos.le
  have hK2 : |K| ≤ |K| * Real.exp x :=
    le_mul_of_one_le_right (abs_nonneg K) hexp1
  have hbound : ‖q‖ ≤ (|b| + |K| + 1) * Real.exp x := by
    have hexp_expand : (|b| + |K| + 1) * Real.exp x =
        |b| * Real.exp x + |K| * Real.exp x + Real.exp x := by ring
    rw [hexp_expand]
    linarith [hnorm]
  have hlogU : Real.log ‖q‖ ≤ x + Real.log (|b| + |K| + 1) := by
    have hpos_q : 0 < ‖q‖ := by linarith
    calc Real.log ‖q‖ ≤ Real.log ((|b| + |K| + 1) * Real.exp x) :=
          Real.log_le_log hpos_q hbound
      _ = Real.log (|b| + |K| + 1) + x := by
          rw [Real.log_mul (by linarith) hexp_pos.ne', Real.log_exp]
      _ = x + Real.log (|b| + |K| + 1) := by ring
  have hsl_log : slope * Real.log ‖q‖ ≤ |slope| * (x + Real.log (|b| + |K| + 1)) := by
    calc slope * Real.log ‖q‖ ≤ |slope| * Real.log ‖q‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self slope) hlog0
      _ ≤ |slope| * (x + Real.log (|b| + |K| + 1)) :=
          mul_le_mul_of_nonneg_left hlogU (abs_nonneg slope)
  show threshold < q.re ∧ slope * Real.log ‖q‖ < q.re
  refine ⟨hq_re, ?_⟩
  linarith [abs_nonneg threshold]

end Hilbert16.OneRateLayers
