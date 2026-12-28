import Hilbert16.CleanRoom.Tools.WidthAtHitControl
/-! # A vanishing free displacement and two dependent scales

Take a free input T with two triangular relations log Z₁ = T and
log Z₀ = Z₁. The width is exp(−Z₀). Changing T from 2x to 2x + exp(−x)
preserves its asymptotic size, but the new width is smaller than every
fixed positive power of its former value.
Source: `02-flags.tex:33–71,192–217`, `05-elimination.tex:69–82,389–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ExponentialWidth

open Filter Real
open scoped Topology

def width (t : ℝ) : ℝ := exp (-exp (exp t))

theorem displacement_small {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) :
    Tendsto (fun i => (2 * x i + exp (-x i)) - 2 * x i) atTop (𝓝 0) := by
  simpa only [add_sub_cancel_left, Function.comp_def] using tendsto_exp_neg_atTop_nhds_zero.comp hx

theorem displaced_lt_power (p : ℕ) {x : ℝ} (large : (p : ℝ) < x) :
    width (2 * x + exp (-x)) < width (2 * x) ^ p := by
  have grow : exp (2 * x) + exp x ≤ exp (2 * x + exp (-x)) := by
    have e : exp (2 * x) * exp (-x) = exp x := by rw [← exp_add]; congr 1; ring
    rw [exp_add]
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (exp (-x))) (exp_pos (2 * x)).le
    rw [mul_add, e, mul_one, add_comm] at h
    exact h
  have lt : (p : ℝ) < exp (exp x) := by
    linarith [add_one_le_exp x, add_one_le_exp (exp x)]
  have scale : (p : ℝ) * exp (exp (2 * x)) < exp (exp (2 * x + exp (-x))) :=
    calc (p : ℝ) * exp (exp (2 * x)) < exp (exp x) * exp (exp (2 * x)) :=
          mul_lt_mul_of_pos_right lt (exp_pos _)
      _ = exp (exp (2 * x) + exp x) := by rw [exp_add, mul_comm]
      _ ≤ exp (exp (2 * x + exp (-x))) := exp_le_exp.mpr grow
  unfold width
  rw [← Real.exp_nat_mul, Real.exp_lt_exp, mul_neg]
  exact neg_lt_neg scale

/-- Selection of any subsequence still fails the lower bound. -/
theorem no_selected_power {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) :
    ¬ ∃ (s : ℕ → ℕ) (p : ℕ), StrictMono s ∧ ∀ᶠ i in atTop,
      width (2 * x (s i)) ^ p ≤ width (2 * x (s i) + exp (-x (s i))) := by
  rintro ⟨s, p, hs, bound⟩
  obtain ⟨i, hi, hlt⟩ :=
    (bound.and ((hx.comp hs.tendsto_atTop).eventually (eventually_gt_atTop (p : ℝ)))).exists
  exact hi.not_gt (displaced_lt_power p hlt)

/-- The same example admits the required comparison against the
corrected reference, for every positive thickness power. -/
theorem corrected_reference (t : ℝ) (J : ℕ) (hJ : 0 < J) :
    0 < width t ^ J ∧ width t ^ J ≤ width t ∧ width t ^ J / width t ^ J = 1 := by
  have h : 0 < width t := exp_pos _
  have small : width t ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)
  refine ⟨pow_pos h _, ?_, div_self (pow_pos h _).ne'⟩
  simpa only [pow_one] using pow_le_pow_of_le_one h.le small hJ

#print axioms corrected_reference
#print axioms displacement_small
#print axioms displaced_lt_power
#print axioms no_selected_power

end Hilbert16.CleanRoom.ExponentialWidth
